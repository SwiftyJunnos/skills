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

// The oracle's entry point, compiled next to the program under test
// (`oracle.py`): `prog FUNC ARGS_JSON` calls the program's function FUNC on the
// arguments and prints one outcome line (tools/README.md, "The outcome format";
// Languages/Go/README.md, "Outcomes"). The program's functions are reached by
// name through `lhlFuncs`, which `oracle.py` generates in `lhlfuncs.go`.
//
// An `[]int` argument is a new slice whose capacity is its length (as the Lean
// side's `Go.ints`). A panic escaping the call is `EXC panic:index`,
// `EXC panic:slice` (the run-time errors of the slice, by their message
// prefix), `EXC panic:explicit` (a panic(v) whose v is not a runtime.Error) or
// `EXC panic:runtime:<message>` for any other run-time error, a divergence.
package main

// Every name this file declares or imports starts with lhl (the frontend
// rejects such names in programs), so no program declaration collides with it.
import (
	lhljson "encoding/json"
	lhlfmt "fmt"
	lhlos "os"
	lhlreflect "reflect"
	lhlruntime "runtime"
	lhlstrings "strings"
)

func lhlRender(v lhlreflect.Value) string {
	switch v.Kind() {
	case lhlreflect.Int:
		return lhlfmt.Sprint(v.Int())
	case lhlreflect.Bool:
		if v.Bool() {
			return "True"
		}
		return "False"
	case lhlreflect.Slice:
		parts := make([]string, v.Len())
		for i := range parts {
			parts[i] = lhlRender(v.Index(i))
		}
		return "[" + lhlstrings.Join(parts, ",") + "]"
	}
	panic("lhl: value outside the slice: " + v.Type().String())
}

func lhlArg(t lhlreflect.Type, raw lhljson.RawMessage) lhlreflect.Value {
	switch t.Kind() {
	case lhlreflect.Int:
		var n lhljson.Number
		if err := lhljson.Unmarshal(raw, &n); err != nil {
			panic(err)
		}
		z, err := n.Int64()
		if err != nil {
			panic(err)
		}
		return lhlreflect.ValueOf(int(z)).Convert(t)
	case lhlreflect.Bool:
		var b bool
		if err := lhljson.Unmarshal(raw, &b); err != nil {
			panic(err)
		}
		return lhlreflect.ValueOf(b).Convert(t)
	case lhlreflect.Slice:
		var xs []lhljson.RawMessage
		if err := lhljson.Unmarshal(raw, &xs); err != nil {
			panic(err)
		}
		s := lhlreflect.MakeSlice(t, len(xs), len(xs))
		for i, x := range xs {
			s.Index(i).Set(lhlArg(t.Elem(), x))
		}
		return s
	}
	panic("lhl: argument type outside the slice: " + t.String())
}

// lhlCall calls f: its results, or the outcome line of the panic that ended it.
func lhlCall(f lhlreflect.Value, args []lhlreflect.Value) (rs []lhlreflect.Value, exc string) {
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		if e, ok := r.(lhlruntime.Error); ok {
			msg := e.Error()
			switch {
			case lhlstrings.HasPrefix(msg, "runtime error: index out of range"):
				exc = "EXC panic:index"
			case lhlstrings.HasPrefix(msg, "runtime error: slice bounds out of range"):
				exc = "EXC panic:slice"
			default:
				exc = "EXC panic:runtime:" + lhlstrings.Join(lhlstrings.Fields(msg), " ")
			}
			return
		}
		exc = "EXC panic:explicit"
	}()
	return f.Call(args), ""
}

func main() {
	f, ok := lhlFuncs[lhlos.Args[1]]
	if !ok {
		panic("lhl: no function " + lhlos.Args[1])
	}
	var raw []lhljson.RawMessage
	d := lhljson.NewDecoder(lhlstrings.NewReader(lhlos.Args[2]))
	d.UseNumber()
	if err := d.Decode(&raw); err != nil {
		panic(err)
	}
	fv := lhlreflect.ValueOf(f)
	if fv.Type().NumIn() != len(raw) {
		panic("lhl: arity")
	}
	args := make([]lhlreflect.Value, len(raw))
	for i, x := range raw {
		args[i] = lhlArg(fv.Type().In(i), x)
	}
	rs, exc := lhlCall(fv, args)
	if exc != "" {
		lhlfmt.Println(exc)
		return
	}
	// Outside the call's recover: a failure to render is the harness's own
	// panic (exit 2, an oracle error), never an outcome.
	parts := make([]string, len(rs))
	for i, r := range rs {
		parts[i] = lhlRender(r)
	}
	if len(rs) == 1 {
		lhlfmt.Println("OK " + parts[0])
	} else {
		lhlfmt.Println("OK (" + lhlstrings.Join(parts, ",") + ")")
	}
}
