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

// gotolhl: the Go slice's analyser, run by ../gotolhl.py after `go vet`.
//
//	gotolhl FILE.go     JSON on stdout: [{"name", "params", "body"}], the Lean
//	                    `Go.Func` fields of each top-level function; or exit 3
//	                    with one stderr line `REJECT <reason>`
//	gotolhl --kinds     the pinned toolchain's AST kinds, one per line
//	                    (`node:`, `op:`, `id:`), and then `table:<key> <verdict>`
//	                    for every entry of the classification (table.go)
//
// Parses with go/parser and type-checks with go/types at language version
// go1.27 (oracle.toml); every node, operator and predeclared identifier is
// looked up in `table` (fail-closed: unclassified or rejected is a rejection).
// Internal errors exit 1, never 3.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"reflect"
	"sort"
	"strings"
)

// Reject is a deliberate rejection (exit 3).
type Reject struct{ msg string }

func reject(fset *token.FileSet, p token.Pos, format string, args ...any) {
	where := ""
	if p.IsValid() {
		where = fmt.Sprintf("line %d: ", fset.Position(p).Line)
	}
	panic(Reject{where + fmt.Sprintf(format, args...)})
}

func main() {
	if len(os.Args) == 2 && os.Args[1] == "--kinds" {
		kinds()
		return
	}
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: gotolhl FILE.go | --kinds")
		os.Exit(2)
	}
	var out []byte
	func() {
		defer func() {
			if r := recover(); r != nil {
				if rj, ok := r.(Reject); ok {
					fmt.Fprintln(os.Stderr, "REJECT "+strings.Join(strings.Fields(rj.msg), " "))
					os.Exit(3)
				}
				panic(r)
			}
		}()
		funcs := analyse(os.Args[1])
		var err error
		out, err = json.Marshal(funcs)
		if err != nil {
			panic(err)
		}
	}()
	fmt.Println(string(out))
}

// kinds prints what the features test compares FEATURES.md and `table` with.
func kinds() {
	fset := token.NewFileSet()
	pkg, err := importer.ForCompiler(fset, "source", nil).Import("go/ast")
	if err != nil {
		panic(err)
	}
	node := pkg.Scope().Lookup("Node").Type().Underlying().(*types.Interface)
	for _, n := range pkg.Scope().Names() {
		tn, ok := pkg.Scope().Lookup(n).(*types.TypeName)
		if ok && tn.Exported() && !types.IsInterface(tn.Type()) &&
			types.Implements(types.NewPointer(tn.Type()), node) {
			fmt.Println("node:" + n)
		}
	}
	for t := token.Token(0); t < 256; t++ {
		if t.IsOperator() {
			fmt.Println("op:" + t.String())
		}
	}
	for _, n := range types.Universe.Names() {
		fmt.Println("id:" + n)
	}
	keys := make([]string, 0, len(table))
	for k := range table {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fmt.Printf("table:%s %s %s\n", k, table[k].kind, table[k].reason)
	}
}

// check looks a key up in the classification; rejected or absent is a rejection.
func check(fset *token.FileSet, p token.Pos, key, what string) {
	v, ok := table[key]
	if !ok {
		reject(fset, p, "unclassified %s %s", what, key)
	}
	if v.kind == rejected {
		reject(fset, p, "%s (%s)", v.reason, strings.SplitN(key, ":", 2)[1])
	}
}

// literal checks a literal's raw token: only integer literals (decimal, hex,
// octal, binary; folded exactly by go/types) and strings (panic's argument
// only) are in the slice; a float, imaginary or rune literal is rejected even
// where its value is an integer (2.0, 1e3, 'a').
func literal(fset *token.FileSet, x *ast.BasicLit) {
	switch x.Kind {
	case token.FLOAT:
		reject(fset, x.Pos(), "floating-point literals (%s)", x.Value)
	case token.IMAG:
		reject(fset, x.Pos(), "imaginary literals (%s)", x.Value)
	case token.CHAR:
		reject(fset, x.Pos(), "rune literals (%s)", x.Value)
	}
}

// asciiIdent: [A-Za-z_][A-Za-z0-9_]*. Go allows Unicode letters and digits;
// the slice does not (the oracle's harness and the Lean names it emits are
// ASCII-only), so any other identifier is rejected.
func asciiIdent(n string) bool {
	for i, c := range n {
		if !(c == '_' || 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' || i > 0 && '0' <= c && c <= '9') {
			return false
		}
	}
	return n != ""
}

// walk classifies every node, operator and predeclared identifier of the file.
func walk(fset *token.FileSet, f *ast.File, info *types.Info) {
	ast.Inspect(f, func(n ast.Node) bool {
		if x, ok := n.(*ast.Ident); ok && !asciiIdent(x.Name) {
			reject(fset, x.Pos(), "non-ASCII identifier (%s)", x.Name)
		}
		return true
	})
	for _, cg := range f.Comments {
		for _, c := range cg.List {
			t := c.Text
			if strings.HasPrefix(t, "//go:") || strings.HasPrefix(t, "//line ") ||
				strings.HasPrefix(t, "/*line ") || strings.HasPrefix(t, "// +build") {
				reject(fset, c.Pos(), "compiler directives (%s)", strings.Fields(t)[0])
			}
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		name := reflect.TypeOf(n).Elem().Name()
		check(fset, n.Pos(), "node:"+name, "node")
		if e, ok := n.(ast.Expr); ok {
			if tv, ok := info.Types[e]; ok && tv.Value != nil {
				// A constant expression: go/types folds it exactly, with the
				// compiler's own go/constant arithmetic, and the translation
				// uses only its value (range-checked where it is emitted). Its
				// operators are not evaluated at run time; its nodes,
				// literals and predeclared identifiers are still classified.
				ast.Inspect(e, func(m ast.Node) bool {
					if m == nil {
						return false
					}
					check(fset, m.Pos(), "node:"+reflect.TypeOf(m).Elem().Name(), "node")
					switch y := m.(type) {
					case *ast.BasicLit:
						literal(fset, y)
					case *ast.Ident:
						if obj := info.ObjectOf(y); obj != nil && obj.Parent() == types.Universe {
							check(fset, y.Pos(), "id:"+y.Name, "predeclared identifier")
						}
					}
					return true
				})
				return false
			}
		}
		switch x := n.(type) {
		case *ast.BasicLit:
			literal(fset, x)
		case *ast.BinaryExpr:
			check(fset, x.OpPos, "op:"+x.Op.String(), "operator")
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				reject(fset, x.OpPos, "pointers (&)")
			}
			check(fset, x.OpPos, "op:"+x.Op.String(), "operator")
		case *ast.AssignStmt:
			check(fset, x.TokPos, "op:"+x.Tok.String(), "operator")
		case *ast.IncDecStmt:
			check(fset, x.TokPos, "op:"+x.Tok.String(), "operator")
		case *ast.BranchStmt:
			if x.Tok != token.BREAK && x.Tok != token.CONTINUE {
				reject(fset, x.Pos(), "%s", x.Tok.String())
			}
			if x.Label != nil {
				reject(fset, x.Pos(), "labels")
			}
		case *ast.Ident:
			if obj := info.ObjectOf(x); obj != nil && obj.Parent() == types.Universe {
				check(fset, x.Pos(), "id:"+x.Name, "predeclared identifier")
			}
		}
		return true
	})
}

func analyse(path string) []string {
	src, err := os.ReadFile(path)
	if err != nil {
		panic(err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, path, src, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		reject(fset, token.NoPos, "syntax error: %v", err)
	}
	sizeBounds(fset, f)
	if f.Name.Name != "main" {
		reject(fset, f.Name.Pos(), "package %s (only package main)", f.Name.Name)
	}
	if len(f.Imports) > 0 {
		reject(fset, f.Imports[0].Pos(), "imports")
	}
	info := &types.Info{
		Types: map[ast.Expr]types.TypeAndValue{},
		Defs:  map[*ast.Ident]types.Object{},
		Uses:  map[*ast.Ident]types.Object{},
	}
	conf := types.Config{GoVersion: "go1.27"}
	if _, err := conf.Check("main", fset, []*ast.File{f}, info); err != nil {
		reject(fset, token.NoPos, "type error: %v", err)
	}
	walk(fset, f, info)
	t := newTranslator(fset, f, info)
	return t.run()
}

// Size bounds (README, "Limits"), measured on the Lean side (elaboration of the
// emitted module and the runs, within the drivers' 300 s): an accepted program
// elaborates and runs well inside them.
const (
	// maxDepth bounds the syntax nesting (the analyser and the emitted terms
	// recurse on it; the module raises maxRecDepth for it).
	maxDepth = 1000
	// maxFuncNodes bounds one function: one Lean definition (a 7000-statement
	// function of about 56000 nodes exceeds Lean's default heartbeats).
	maxFuncNodes = 12000
	// maxFileNodes, maxFuncs and maxNameLen bound the module: its rfl lookup
	// theorems compare each name with every earlier one (quadratic in the
	// function count and linear in the name length: 101 functions with short
	// names 9 s, 201 31 s, 501 177 s; 65 with 32-character names sharing their
	// prefix 29 s, 101 69 s, 101 with 1000-character names over 600 s).
	// maxFuncs is checked by the translator after the call graph, so a long
	// call chain keeps its reason.
	maxFileNodes = 50000
	maxFuncs     = 64
	maxNameLen   = 32
	// maxLoopNesting bounds nested for loops: the iterations multiply, so a
	// deeper nest of even two-iteration loops (2^30 for 30 of them)
	// exceeds the step budget, a FUEL against gc's value; rejected instead.
	maxLoopNesting = 8
)

// sizeBounds checks the bounds above with an explicit stack, before anything
// else walks the tree.
func sizeBounds(fset *token.FileSet, f *ast.File) {
	type frame struct {
		n     ast.Node
		loops int
	}
	var stack []frame
	total, inFunc := 0, 0
	var fn *ast.FuncDecl
	ast.Inspect(f, func(n ast.Node) bool {
		if n == nil {
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if top.n == fn {
				fn = nil
			}
			return false
		}
		loops := 0
		if len(stack) > 0 {
			loops = stack[len(stack)-1].loops
		}
		if _, ok := n.(*ast.ForStmt); ok {
			loops++
			if loops > maxLoopNesting {
				reject(fset, n.Pos(), "for loops nested deeper than %d (program size)", maxLoopNesting)
			}
		}
		stack = append(stack, frame{n, loops})
		if len(stack) > maxDepth {
			reject(fset, n.Pos(), "syntax nested deeper than %d (program size)", maxDepth)
		}
		if d, ok := n.(*ast.FuncDecl); ok && fn == nil {
			fn, inFunc = d, 0
			if len(d.Name.Name) > maxNameLen {
				reject(fset, n.Pos(), "function name longer than %d characters (program size)", maxNameLen)
			}
		}
		total++
		if total > maxFileNodes {
			reject(fset, n.Pos(), "more than %d syntax nodes (program size)", maxFileNodes)
		}
		if fn != nil {
			inFunc++
			if inFunc > maxFuncNodes {
				reject(fset, fn.Pos(), "function %s of more than %d syntax nodes (program size)", fn.Name.Name, maxFuncNodes)
			}
		}
		return true
	})
}
