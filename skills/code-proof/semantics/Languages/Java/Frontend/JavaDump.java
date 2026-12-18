// Copyright (c) Meta Platforms, Inc. and affiliates.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// The Java frontend's view of a program: javac's attributed tree as JSON.
//
//     java JavaDump.java --kinds          every com.sun.source.tree.Tree.Kind, one per line
//     java JavaDump.java FILE.java DEPTH  the tree of FILE.java as one JSON object
//
// Compile first: FILE.java is parsed, attributed and flow-analysed (task.analyze()),
// then compiled to class files in a temporary directory (task.generate()), with the
// pinned flags (--release 25 -proc:none, Languages/Java/oracle.toml). Any javac error
// is a rejection: one stderr line `REJECT javac: <message>` and exit 3. The tree is
// dumped after analysis and before generation (generation lowers trees in place).
//
// Bounds (java2lhl.py passes DEPTH, its MAX_DEPTH): the whole run happens on a thread
// with a STACK-byte stack. Right after parsing, a tree nested deeper than DEPTH nodes
// is a rejection (`REJECT nesting depth ...`), so analysis, the dump and the
// translator only ever see bounded nesting; a StackOverflowError anywhere (javac's
// recursive parser on still deeper source) is a rejection too, never a crash.
// A package declaration is a rejection right after parsing (`REJECT line N: packages
// (PACKAGE)`, the reason of kinds.py): it moves the class files into subdirectories.
// After generation, "frames" gives each method of the top-level classes its frame
// size from its class file's Code attribute: [max_stack, max_locals] in slots. The
// class files are found by walking the output directory and matching each one's
// own name against the binary name of the class; a class without its class file is
// a rejection (`... (frame sizes)`), never an exception.
//
// Every node: "k" (Tree.Kind), "line", "src" (the source text of the node, when it
// has an end position), "type" (the attributed TypeMirror, Trees.getTypeMirror),
// "el" (the attributed Element: kind, name, owner's qualified name, signature,
// origin, and "id", the same number for the same Element everywhere in the file),
// "gen": true for a node javac synthesised (no end position), and one field per
// getter of the node's com.sun.source.tree interfaces (by reflection, so every Kind
// is dumped the same way; the name is the getter's without "get").
import com.sun.source.tree.*;
import com.sun.source.util.*;
import java.lang.classfile.Attributes;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.MethodModel;
import java.lang.reflect.Method;
import java.nio.file.*;
import java.util.*;
import javax.lang.model.element.*;
import javax.lang.model.util.Elements;
import javax.tools.*;

public class JavaDump {
  static Trees trees;
  static Elements elements;
  static CompilationUnitTree unit;
  static SourcePositions pos;
  static CharSequence text;
  static final IdentityHashMap<Tree, TreePath> paths = new IdentityHashMap<>();
  static final IdentityHashMap<Element, Integer> ids = new IdentityHashMap<>();

  static final long STACK = 1L << 30;

  public static void main(String[] args) throws Exception {
    if (args.length == 1 && args[0].equals("--kinds")) {
      for (Tree.Kind k : Tree.Kind.values()) System.out.println(k.name());
      return;
    }
    Throwable[] err = new Throwable[1];
    Thread t = new Thread(null, () -> {
      try {
        run(args[0], Integer.parseInt(args[1]));
      } catch (Throwable e) {
        for (Throwable c = e; c != null; c = c.getCause()) {
          if (c instanceof StackOverflowError) {
            System.err.println("REJECT line 1: nesting too deep for javac's parser (nesting depth)");
            System.exit(3);
          }
        }
        err[0] = e;
      }
    }, "javadump", STACK);
    t.start();
    t.join();
    if (err[0] instanceof Exception e) throw e;
    if (err[0] != null) throw new RuntimeException(err[0]);
  }

  /** The nesting depth of `t`: the number of nodes on its longest root path. */
  static int depth(Tree t) {
    int[] max = {0};
    new TreeScanner<Void, Integer>() {
      public Void scan(Tree n, Integer d) {
        if (n == null) return null;
        if (d + 1 > max[0]) max[0] = d + 1;
        return super.scan(n, d + 1);
      }
    }.scan(t, 0);
    return max[0];
  }

  static void run(String file, int maxDepth) throws Exception {
    JavaCompiler c = ToolProvider.getSystemJavaCompiler();
    DiagnosticCollector<JavaFileObject> diags = new DiagnosticCollector<>();
    Path out = Files.createTempDirectory("javadump-");
    try (StandardJavaFileManager fm = c.getStandardFileManager(diags, Locale.ROOT, null)) {
      JavacTask task = (JavacTask) c.getTask(null, fm, diags,
          List.of("--release", "25", "-proc:none", "-d", out.toString()), null,
          fm.getJavaFileObjects(file));
      List<CompilationUnitTree> units = new ArrayList<>();
      task.parse().forEach(units::add);
      reject(diags);
      int d = depth(units.get(0));
      if (d > maxDepth) {
        System.err.println("REJECT line 1: nesting depth " + d + ", more than " + maxDepth + " (nesting depth)");
        System.exit(3);
      }
      asciiNames(units.get(0), Trees.instance(task).getSourcePositions());
      PackageTree pkg = units.get(0).getPackage();
      if (pkg != null) {
        long s = Trees.instance(task).getSourcePositions().getStartPosition(units.get(0), pkg);
        System.err.println("REJECT line " + (s >= 0 ? units.get(0).getLineMap().getLineNumber(s) : 1)
            + ": packages (PACKAGE)");
        System.exit(3);
      }
      task.analyze();
      reject(diags);
      trees = Trees.instance(task);
      elements = task.getElements();
      pos = trees.getSourcePositions();
      unit = units.get(0);
      text = unit.getSourceFile().getCharContent(true);
      new TreePathScanner<Void, Void>() {
        public Void scan(Tree t, Void p) {
          if (t != null) paths.put(t, new TreePath(getCurrentPath(), t));
          return super.scan(t, p);
        }
      }.scan(unit, null);
      StringBuilder sb = new StringBuilder();
      dump(unit, sb);
      task.generate();
      reject(diags);
      sb.setLength(sb.length() - 1);
      sb.append(",\"frames\":");
      frames(out, unit, sb);
      sb.append('}');
      System.out.println(sb);
    } finally {
      try (var w = Files.walk(out)) {
        w.sorted(Comparator.reverseOrder()).forEach(p -> p.toFile().delete());
      }
    }
  }

  /** Rejects a non-ASCII identifier (`REJECT line N: non-ASCII identifier U+XXXX
   * (identifiers)`): every Name-valued getter of every node of the parse tree, by
   * reflection as in `dump`, so the check sees the names javac resolved (Unicode
   * escapes decoded, identifier-ignorable characters dropped), whatever node holds
   * them. Runs right after parsing: a non-ASCII record name would otherwise fail
   * class-file generation under the pinned C locale, and the oracle mangles
   * non-ASCII method names. */
  static void asciiNames(CompilationUnitTree u, SourcePositions sp) {
    new TreeScanner<Void, Void>() {
      public Void scan(Tree t, Void p) {
        if (t == null) return null;
        for (Class<?> i : interfaces(t.getClass())) {
          for (Method m : i.getMethods()) {
            if (m.getParameterCount() != 0 || !Name.class.isAssignableFrom(m.getReturnType())) continue;
            Object v;
            try {
              v = m.invoke(t);
            } catch (ReflectiveOperationException | RuntimeException ex) {
              continue;
            }
            if (v == null) continue;
            String s = v.toString();
            int bad = s.codePoints().filter(c -> c > 0x7f).findFirst().orElse(-1);
            if (bad >= 0) {
              long st = sp.getStartPosition(u, t);
              System.err.println("REJECT line " + (st >= 0 ? u.getLineMap().getLineNumber(st) : 1)
                  + ": non-ASCII identifier " + String.format("U+%04X", bad) + " (identifiers)");
              System.exit(3);
            }
          }
        }
        return super.scan(t, p);
      }
    }.scan(u, null);
  }

  /** {"name": [max_stack, max_locals], ...} over the methods (not constructors or
   * initialisers) of the top-level classes' class files, found by walking `out`. */
  static void frames(Path out, CompilationUnitTree unit, StringBuilder sb) throws Exception {
    Map<String, ClassModel> byName = new HashMap<>();
    try (var w = Files.walk(out)) {
      for (Path p : (Iterable<Path>) w.filter(f -> f.toString().endsWith(".class"))::iterator) {
        ClassModel cm = ClassFile.of().parse(p);
        byName.put(cm.thisClass().asInternalName(), cm);
      }
    }
    sb.append('{');
    boolean first = true;
    for (Tree td : unit.getTypeDecls()) {
      if (!(td instanceof ClassTree ct)) continue;
      Element el = trees.getElement(paths.get(ct));
      String name = el instanceof TypeElement te
          ? elements.getBinaryName(te).toString().replace('.', '/') : String.valueOf(ct.getSimpleName());
      ClassModel cm = byName.get(name);
      if (cm == null) {
        long s = pos.getStartPosition(unit, ct);
        System.err.println("REJECT line " + (s >= 0 ? unit.getLineMap().getLineNumber(s) : 1)
            + ": no class file for " + name + " (frame sizes)");
        System.exit(3);
      }
      for (MethodModel m : cm.methods()) {
        String n = m.methodName().stringValue();
        var code = m.findAttribute(Attributes.code());
        if (n.startsWith("<") || code.isEmpty()) continue;
        if (!first) sb.append(',');
        first = false;
        str(n, sb);
        sb.append(":[").append(code.get().maxStack()).append(',').append(code.get().maxLocals()).append(']');
      }
    }
    sb.append('}');
  }

  static void reject(DiagnosticCollector<JavaFileObject> diags) {
    for (Diagnostic<?> d : diags.getDiagnostics()) {
      if (d.getKind() == Diagnostic.Kind.ERROR) {
        String m = d.getMessage(Locale.ROOT).split("\n")[0];
        System.err.println("REJECT javac: line " + d.getLineNumber() + ": " + m);
        System.exit(3);
      }
    }
  }

  static void str(String s, StringBuilder sb) {
    sb.append('"');
    for (int i = 0; i < s.length(); i++) {
      char ch = s.charAt(i);
      switch (ch) {
        case '"' -> sb.append("\\\"");
        case '\\' -> sb.append("\\\\");
        default -> {
          if (ch < 0x20 || ch > 0x7e) sb.append(String.format("\\u%04x", (int) ch));
          else sb.append(ch);
        }
      }
    }
    sb.append('"');
  }

  static void value(Object v, StringBuilder sb) {
    if (v == null) sb.append("null");
    else if (v instanceof Tree t) dump(t, sb);
    else if (v instanceof Boolean b) sb.append(b);
    else if (v instanceof Integer || v instanceof Long) sb.append(v);
    else if (v instanceof Iterable<?> it) {
      sb.append('[');
      boolean first = true;
      for (Object x : it) {
        if (!first) sb.append(',');
        first = false;
        value(x, sb);
      }
      sb.append(']');
    } else str(v.toString(), sb);
  }

  static void element(Element e, StringBuilder sb) {
    sb.append("{\"kind\":");
    str(e.getKind().name(), sb);
    sb.append(",\"name\":");
    str(e.getSimpleName().toString(), sb);
    sb.append(",\"sig\":");
    str(e.toString(), sb);
    Element o = e.getEnclosingElement();
    sb.append(",\"owner\":");
    if (o instanceof QualifiedNameable q) str(q.getQualifiedName().toString(), sb);
    else if (o != null) str(o.toString(), sb);
    else sb.append("null");
    sb.append(",\"origin\":");
    str(elements.getOrigin(e).name(), sb);
    sb.append(",\"id\":").append(ids.computeIfAbsent(e, k -> ids.size()));
    sb.append('}');
  }

  static void dump(Tree t, StringBuilder sb) {
    sb.append("{\"k\":");
    str(t.getKind().name(), sb);
    long s = pos.getStartPosition(unit, t), e = pos.getEndPosition(unit, t);
    sb.append(",\"line\":").append(s >= 0 ? unit.getLineMap().getLineNumber(s) : -1);
    if (s >= 0 && e >= s) {
      sb.append(",\"src\":");
      str(text.subSequence((int) s, (int) e).toString(), sb);
    } else sb.append(",\"gen\":true");
    TreePath p = paths.get(t);
    if (p != null) {
      var ty = trees.getTypeMirror(p);
      if (ty != null) {
        sb.append(",\"tm\":");
        str(ty.toString(), sb);
      }
      Element el = trees.getElement(p);
      if (el != null) {
        sb.append(",\"el\":");
        element(el, sb);
      }
    }
    TreeSet<String> seen = new TreeSet<>();
    for (Class<?> i : interfaces(t.getClass())) {
      for (Method m : i.getMethods()) {
        String n = m.getName();
        if (m.getParameterCount() != 0 || m.getDeclaringClass() == Tree.class) continue;
        if (!(n.startsWith("get") || n.startsWith("is") || n.startsWith("has"))) continue;
        if (m.isAnnotationPresent(Deprecated.class) || !seen.add(n)) continue;
        Object v;
        try {
          v = m.invoke(t);
        } catch (ReflectiveOperationException | RuntimeException ex) {
          continue;
        }
        sb.append(",");
        str(n.startsWith("get") ? Character.toLowerCase(n.charAt(3)) + n.substring(4) : n, sb);
        sb.append(':');
        value(v, sb);
      }
    }
    sb.append('}');
  }

  /** The com.sun.source.tree interfaces a tree class implements, sorted by name. */
  static List<Class<?>> interfaces(Class<?> c) {
    TreeMap<String, Class<?>> out = new TreeMap<>();
    Deque<Class<?>> todo = new ArrayDeque<>();
    for (Class<?> k = c; k != null; k = k.getSuperclass()) todo.addAll(List.of(k.getInterfaces()));
    while (!todo.isEmpty()) {
      Class<?> i = todo.pop();
      if (i.getPackageName().equals("com.sun.source.tree")) out.put(i.getName(), i);
      todo.addAll(List.of(i.getInterfaces()));
    }
    return new ArrayList<>(out.values());
  }
}
