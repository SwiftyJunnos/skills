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

// The C# oracle's harness: load a program compiled by the pinned csc (a library),
// call one static method of its class with JSON arguments read at the parameter
// types, and print the outcome line of `tools/README.md`:
//
//   Harness.dll PROG.dll METHOD ARGS_JSON
//
//   OK <value>         int/long in decimal, bool True/False, a null int?/long? None,
//                      List<long> [a,b], a value tuple (a,b), void ()
//   EXC <class>        the runtime class name of the exception that escaped the call
//   exit 2 + stderr    the harness cannot run the case (arguments outside the
//                      parameter types, no such method): an error, never an outcome
//
// The harness is its own assembly, compiled apart from the program (Frontend/cstool.py),
// so nothing the program declares can shadow what it uses; the frontend admits no
// static state, static constructor or module initializer, so the call is the only
// user code that runs. The call runs on a thread with a fixed 64 MiB stack (not the
// inherited ulimit).
using System;
using System.Collections;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using System.Text.Json;
using System.Threading;

static class Harness {
  sealed class ArgError : Exception { public ArgError(string m) : base(m) { } }

  static int Main(string[] args) {
    if (args.Length != 3) { Console.Error.WriteLine("usage: Harness PROG.dll METHOD ARGS_JSON"); return 2; }
    MethodInfo m;
    object?[] actual;
    try {
      var asm = Assembly.LoadFrom(args[0]);
      var classes = asm.GetTypes().Where(t => string.IsNullOrEmpty(t.Namespace) && t.IsClass && t.IsAbstract && t.IsSealed
                                              && !t.Name.StartsWith("<") && t.DeclaringType == null).ToList();
      if (classes.Count != 1) throw new ArgError($"expected one static class, found {classes.Count}");
      var ms = classes[0].GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)
                         .Where(x => x.Name == args[1]).ToList();
      if (ms.Count != 1) throw new ArgError($"no single method {args[1]}");
      m = ms[0];
      using var doc = JsonDocument.Parse(args[2]);
      var arr = doc.RootElement;
      var ps = m.GetParameters();
      if (arr.ValueKind != JsonValueKind.Array || arr.GetArrayLength() != ps.Length) throw new ArgError("argument count");
      actual = ps.Select((p, i) => Arg(p.ParameterType, arr[i])).ToArray();
    } catch (Exception e) {
      Console.Error.WriteLine("harness: " + e.Message);
      return 2;
    }
    // Only the call is inside the try: an exception of the harness itself (rendering)
    // is an error (exit 2), never an outcome.
    object? result = null;
    Exception? thrown = null;
    var th = new Thread(() => {
      try {
        result = m.Invoke(null, BindingFlags.DoNotWrapExceptions, null, actual, CultureInfo.InvariantCulture);
      } catch (Exception e) {
        thrown = e;
      }
    }, 64 << 20);
    th.Start();
    th.Join();
    string line;
    try {
      line = thrown != null ? "EXC " + thrown.GetType().Name : "OK " + (m.ReturnType == typeof(void) ? "()" : Render(result));
    } catch (Exception e) {
      Console.Error.WriteLine("harness: " + e.Message);
      return 2;
    }
    Console.Out.Write(line + "\n");
    Console.Out.Flush();
    return 0;
  }

  static long Int(JsonElement e, long lo, long hi) {
    if (e.ValueKind != JsonValueKind.Number || !e.TryGetInt64(out var v) || e.GetRawText().Any(c => c is '.' or 'e' or 'E') || v < lo || v > hi)
      throw new ArgError($"argument {e.GetRawText()} outside the parameter type");
    return v;
  }

  static object? Arg(Type t, JsonElement e) {
    if (t == typeof(int)) return (int)Int(e, int.MinValue, int.MaxValue);
    if (t == typeof(long)) return Int(e, long.MinValue, long.MaxValue);
    if (t == typeof(bool)) {
      if (e.ValueKind == JsonValueKind.True) return true;
      if (e.ValueKind == JsonValueKind.False) return false;
      throw new ArgError("bool argument");
    }
    if (t == typeof(int?)) return e.ValueKind == JsonValueKind.Null ? null : (int?)(int)Int(e, int.MinValue, int.MaxValue);
    if (t == typeof(long?)) return e.ValueKind == JsonValueKind.Null ? null : (long?)Int(e, long.MinValue, long.MaxValue);
    if (t == typeof(List<long>)) {
      if (e.ValueKind != JsonValueKind.Array) throw new ArgError("List<long> argument");
      var l = new List<long>();
      foreach (var x in e.EnumerateArray()) l.Add(Int(x, long.MinValue, long.MaxValue));
      return l;
    }
    throw new ArgError($"parameter type {t} outside the slice");
  }

  static string Render(object? v) {
    switch (v) {
      case null: return "None";
      case bool b: return b ? "True" : "False";
      case int i: return i.ToString(CultureInfo.InvariantCulture);
      case long l: return l.ToString(CultureInfo.InvariantCulture);
      case List<long> xs: return "[" + string.Join(",", xs.Select(x => x.ToString(CultureInfo.InvariantCulture))) + "]";
      case ITuple t when v.GetType().IsValueType: {
        var sb = new StringBuilder("(");
        for (int i = 0; i < t.Length; i++) { if (i > 0) sb.Append(','); sb.Append(Render(t[i])); }
        return sb.Append(')').ToString();
      }
    }
    throw new InvalidOperationException($"harness: result of type {v.GetType()} outside the slice");
  }
}
