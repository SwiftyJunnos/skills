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

// The Java oracle: run one call of a program's static method under the pinned JDK
// (Languages/Java/oracle.toml) and print its outcome canonically, one line, as
// tools/Harness/Java.lean renders the interpreter's.
//
//     java -ea -esa -XX:AutoBoxCacheMax=127 -cp DIR lhl.Oracle CLASS FUNC ARGS_JSON
//
// DIR holds the compiled program (its top-level class CLASS, in the unnamed package)
// and this class, compiled by hooks.py with the pinned javac flags. The oracle is in
// package `lhl` and names every library type it uses by its qualified name, so no
// class of the program (unnamed package) can shadow what it uses; it reads all it
// needs before the program's code runs. ARGS_JSON is a JSON array of integers,
// booleans, null and arrays (of integers and null), converted by FUNC's parameter
// types: int, long, boolean, java.lang.Long, java.util.List/ArrayList (a fresh
// java.util.ArrayList of Long). The outcome is `OK <value>` or `EXC <simple class
// name>` for a throwable escaping the call. Rendering happens outside the call; a
// result containing an invalidated subList view cannot be rendered (iterating it
// throws ConcurrentModificationException): the line `UNRENDERABLE <class>`, as the
// Lean harness prints for a result with a stale view. A value outside the slice is
// the oracle's own error.
package lhl;

public final class Oracle {
  private static final String PIN = "25.0.4.1+1-LTS";

  public static void main(String[] args) throws Throwable {
    check();
    java.lang.Class<?> cls = java.lang.Class.forName(args[0], false, Oracle.class.getClassLoader());
    java.lang.reflect.Method m = null;
    for (java.lang.reflect.Method x : cls.getDeclaredMethods()) {
      if (x.getName().equals(args[1]) && java.lang.reflect.Modifier.isStatic(x.getModifiers()) && !x.isSynthetic()) {
        if (m != null) throw new java.lang.IllegalStateException("oracle: overloaded " + args[1]);
        m = x;
      }
    }
    if (m == null) throw new java.lang.IllegalStateException("oracle: no static method " + args[1]);
    m.setAccessible(true);
    java.util.List<java.lang.Object> json = new Json(args[2]).array();
    java.lang.Class<?>[] ps = m.getParameterTypes();
    if (json.size() != ps.length) throw new java.lang.IllegalStateException("oracle: arity of " + args[1]);
    java.lang.Object[] vs = new java.lang.Object[ps.length];
    for (int i = 0; i < ps.length; i++) vs[i] = arg(ps[i], json.get(i));
    java.lang.Object r;
    java.lang.String line;
    try {
      r = m.invoke(null, vs);
      line = null;
    } catch (java.lang.reflect.InvocationTargetException e) {
      r = null;
      line = "EXC " + e.getCause().getClass().getSimpleName();
    }
    if (line == null) {
      java.lang.StringBuilder sb = new java.lang.StringBuilder("OK ");
      try {
        render(r, sb);
        line = sb.toString();
      } catch (java.util.ConcurrentModificationException e) {
        line = "UNRENDERABLE " + e.getClass().getSimpleName();
      }
    }
    java.lang.System.out.println(line);
  }

  /** The runtime is the pinned one, and nothing changed its flags. */
  static void check() {
    java.lang.String v = java.lang.System.getProperty("java.runtime.version");
    if (!PIN.equals(v)) throw new java.lang.IllegalStateException("oracle: runtime " + v + ", not " + PIN);
    for (java.lang.String k : new java.lang.String[] {"JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS"}) {
      if (java.lang.System.getenv(k) != null) throw new java.lang.IllegalStateException("oracle: " + k + " is set");
    }
    if (java.lang.System.getProperty("java.lang.Integer.IntegerCache.high") != null) {
      throw new java.lang.IllegalStateException("oracle: IntegerCache.high is set");
    }
    java.util.List<java.lang.String> flags =
        java.lang.management.ManagementFactory.getRuntimeMXBean().getInputArguments();
    if (!flags.equals(java.util.List.of("-ea", "-esa", "-XX:AutoBoxCacheMax=127"))) {
      throw new java.lang.IllegalStateException("oracle: JVM flags " + flags);
    }
  }

  static java.lang.Object arg(java.lang.Class<?> p, java.lang.Object j) {
    if (j == null && java.lang.Record.class.isAssignableFrom(p)) return null;
    if (p == long.class && j instanceof java.math.BigInteger b) return b.longValueExact();
    if (p == int.class && j instanceof java.math.BigInteger b) return b.intValueExact();
    if (p == boolean.class && j instanceof java.lang.Boolean b) return b;
    if (p == java.lang.Long.class) {
      if (j == null) return null;
      if (j instanceof java.math.BigInteger b) return java.lang.Long.valueOf(b.longValueExact());
    }
    if (p == java.util.List.class || p == java.util.ArrayList.class) {
      if (j == null) return null;
      if (j instanceof java.util.List<?> xs) {
        java.util.ArrayList<java.lang.Long> out = new java.util.ArrayList<>();
        for (java.lang.Object x : xs) {
          if (x == null) out.add(null);
          else if (x instanceof java.math.BigInteger b) out.add(java.lang.Long.valueOf(b.longValueExact()));
          else throw new java.lang.IllegalStateException("oracle: list element outside Long: " + x);
        }
        return out;
      }
    }
    throw new java.lang.IllegalStateException("oracle: argument " + j + " for parameter type " + p);
  }

  static void render(java.lang.Object v, java.lang.StringBuilder sb) {
    if (v == null) sb.append("null");
    else if (v instanceof java.lang.Long || v instanceof java.lang.Integer) sb.append(v.toString());
    else if (v instanceof java.lang.Boolean b) sb.append(b ? "true" : "false");
    else if (v instanceof java.util.List<?> xs) {
      // toArray: SubList checks for comodification (an invalidated view throws).
      java.lang.Object[] es = xs.toArray();
      sb.append('[');
      for (int i = 0; i < es.length; i++) {
        if (i > 0) sb.append(',');
        render(es[i], sb);
      }
      sb.append(']');
    } else if (v instanceof java.lang.Record r) {
      sb.append(r.getClass().getSimpleName()).append('(');
      java.lang.reflect.RecordComponent[] cs = r.getClass().getRecordComponents();
      for (int i = 0; i < cs.length; i++) {
        if (i > 0) sb.append(',');
        try {
          java.lang.reflect.Method acc = cs[i].getAccessor();
          acc.setAccessible(true);
          render(acc.invoke(r), sb);
        } catch (java.lang.ReflectiveOperationException e) {
          throw new java.lang.IllegalStateException("oracle: record accessor", e);
        }
      }
      sb.append(')');
    } else throw new java.lang.IllegalStateException("oracle: value outside the slice: " + v.getClass());
  }

  /** A JSON reader for arrays, integers, booleans and null. */
  static final class Json {
    final java.lang.String s;
    int i = 0;

    Json(java.lang.String s) {
      this.s = s;
    }

    java.util.List<java.lang.Object> array() {
      java.lang.Object v = value();
      ws();
      if (i != s.length() || !(v instanceof java.util.List<?>)) throw new java.lang.IllegalStateException("oracle: bad JSON " + s);
      @SuppressWarnings("unchecked")
      java.util.List<java.lang.Object> l = (java.util.List<java.lang.Object>) v;
      return l;
    }

    void ws() {
      while (i < s.length() && " \t\n\r".indexOf(s.charAt(i)) >= 0) i++;
    }

    java.lang.Object value() {
      ws();
      if (s.startsWith("null", i)) { i += 4; return null; }
      if (s.startsWith("true", i)) { i += 4; return java.lang.Boolean.TRUE; }
      if (s.startsWith("false", i)) { i += 5; return java.lang.Boolean.FALSE; }
      if (s.charAt(i) == '[') {
        i++;
        java.util.List<java.lang.Object> out = new java.util.ArrayList<>();
        ws();
        if (s.charAt(i) == ']') { i++; return out; }
        while (true) {
          out.add(value());
          ws();
          char c = s.charAt(i++);
          if (c == ']') return out;
          if (c != ',') throw new java.lang.IllegalStateException("oracle: bad JSON " + s);
        }
      }
      int j = i;
      if (s.charAt(i) == '-') i++;
      while (i < s.length() && java.lang.Character.isDigit(s.charAt(i))) i++;
      if (j == i || (s.charAt(j) == '-' && j + 1 == i)) throw new java.lang.IllegalStateException("oracle: bad JSON " + s);
      return new java.math.BigInteger(s.substring(j, i));
    }
  }
}
