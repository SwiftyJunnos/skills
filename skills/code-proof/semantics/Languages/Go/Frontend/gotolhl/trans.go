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

package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// translator emits one Lean `Go.Func` literal per top-level function.
//
// The rules that make the tree semantics of `Go.Semantics` exact (README.md):
//
//   - Aliasing: the only write into a backing array in the slice is an append
//     that fits the capacity. `append` is admitted only as `x = append(x, ...)`
//     on a local `x` that owns its array: every value it is assigned is fresh
//     (its zero value, nil, a composite literal, its own append), and it is used
//     only as len(x), x[i], the source of append(y, x...), an assignment target
//     or a returned operand, so no other slice ever shares its array.
//   - Evaluation order: gc evaluates the calls of an expression before its
//     index and slice operations, and orders those two kinds among themselves
//     differently from the source too; operands are rejected when two of them,
//     neither inside the other, contain operations of different kinds among
//     {call, index, slice} (all three are the only operations that may panic or
//     not terminate).
//   - Recursion is rejected (Go's stack limit is the machine's: 1 GB of stack).
type translator struct {
	fset  *token.FileSet
	file  *ast.File
	info  *types.Info
	decls []*ast.FuncDecl
	// per function
	slots   map[types.Object]int
	nslots  int
	owned   map[types.Object]bool
	results []int // slots of the named results, if any
	// whole program (`mayAppended`)
	inexact   map[types.Object]bool
	inexactFn map[types.Object]bool
}

func newTranslator(fset *token.FileSet, f *ast.File, info *types.Info) *translator {
	return &translator{fset: fset, file: f, info: info}
}

func (t *translator) rej(n ast.Node, format string, args ...any) {
	var p token.Pos
	if n != nil {
		p = n.Pos()
	}
	reject(t.fset, p, format, args...)
}

// topFunc is the top-level function an identifier names, if any.
func (t *translator) topFunc(e ast.Expr) *types.Func {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	f, ok := t.info.Uses[id].(*types.Func)
	if !ok || f.Parent() != f.Pkg().Scope() {
		return nil
	}
	return f
}

// builtin is the predeclared function an identifier names ("" if none).
func (t *translator) builtin(e ast.Expr) string {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return ""
	}
	if b, ok := t.info.Uses[id].(*types.Builtin); ok {
		return b.Name()
	}
	return ""
}

func (t *translator) run() []string {
	names := map[string]bool{}
	for _, d := range t.file.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok {
			t.rej(d, "package-level declarations (only functions)")
		}
		n := fd.Name.Name
		switch {
		case fd.Recv != nil:
			t.rej(fd, "methods")
		case fd.Type.TypeParams != nil:
			t.rej(fd, "generics (type parameters)")
		case fd.Body == nil:
			t.rej(fd, "functions without a body")
		case n == "main" || n == "init" || n == "_":
			t.rej(fd, "func %s (the oracle's harness defines the program's entry point)", n)
		case types.Universe.Lookup(n) != nil:
			// It would shadow the predeclared identifier in the whole package,
			// the oracle's harness included: a predeclared name always means
			// the predeclared object.
			t.rej(fd, "function name %s shadows a predeclared identifier", n)
		case strings.HasPrefix(n, "lhl"):
			t.rej(fd, "function name %s (the prefix lhl is the oracle harness's)", n)
		}
		names[n] = true
		t.decls = append(t.decls, fd)
	}
	t.noRecursion()
	if len(t.decls) > maxFuncs {
		t.rej(t.decls[maxFuncs], "more than %d functions (program size)", maxFuncs)
	}
	t.mayAppended()
	out := []string{}
	for _, fd := range t.decls {
		out = append(out, t.function(fd))
	}
	return out
}

// noRecursion rejects every cycle of the call graph.
func (t *translator) noRecursion() {
	calls := map[string][]string{}
	pos := map[string]ast.Node{}
	for _, fd := range t.decls {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if c, ok := n.(*ast.CallExpr); ok {
				if f := t.topFunc(c.Fun); f != nil {
					calls[fd.Name.Name] = append(calls[fd.Name.Name], f.Name())
				}
			}
			return true
		})
		pos[fd.Name.Name] = fd
	}
	state := map[string]int{} // 1 on the stack, 2 done
	depth := map[string]int{} // the longest call chain from f, f included
	var visit func(f string, path []string)
	visit = func(f string, path []string) {
		switch state[f] {
		case 1:
			t.rej(pos[f], "recursion (%s)", strings.Join(append(path, f), " -> "))
		case 2:
			return
		}
		state[f] = 1
		d := 1
		for _, g := range calls[f] {
			visit(g, append(path, f))
			d = max(d, depth[g]+1)
		}
		depth[f] = d
		if d > maxCallDepth {
			t.rej(pos[f], "call chains deeper than %d functions (stack depth)", maxCallDepth)
		}
		state[f] = 2
	}
	for _, fd := range t.decls {
		visit(fd.Name.Name, nil)
	}
}

// maxCallDepth bounds the call chains of an accepted program, so neither side
// can run out of stack: gc's goroutine stack grows to 1 GB and a frame of a
// slice function (ints, bools and slice headers only, no arrays) is at most a
// few hundred bytes, and the interpreter's nesting is bounded with it. Without
// recursion the longest chain is the call graph's longest path.
const maxCallDepth = 64

// maxLocals bounds the variables of a function (parameters, results and
// locals, one slot each): the interpreter's frame is an association list, so a
// step costs time linear in it (an endless loop beside 1300 locals takes 205 s
// to spend 10^7 steps, beside 256 47 s, beside 128 28 s).
const maxLocals = 128

// ---- types

func isInt(ty types.Type) bool { return types.Identical(ty, types.Typ[types.Int]) }
func isBool(ty types.Type) bool {
	return types.Identical(ty, types.Typ[types.Bool]) || types.Identical(ty, types.Typ[types.UntypedBool])
}
func isInts(ty types.Type) bool { return types.Identical(ty, types.NewSlice(types.Typ[types.Int])) }

func (t *translator) checkType(n ast.Node, ty types.Type) {
	if !isInt(ty) && !isBool(ty) && !isInts(ty) {
		t.rej(n, "values of type %s (only int, bool, []int)", ty)
	}
}

func zero(ty types.Type) string {
	switch {
	case isInt(ty):
		return "(.const (.int 0))"
	case isBool(ty):
		return "(.const (.bool false))"
	default:
		return nilSlice
	}
}

// The nil []int: no elements, capacity 0.
const nilSlice = "(.const (.slice [] [] true))"

// ---- slots

func (t *translator) fresh() int { t.nslots++; return t.nslots - 1 }

// slot of a local variable, allocated at its first sight (its declaration).
func (t *translator) slot(id *ast.Ident) string {
	if id.Name == "_" {
		return "none"
	}
	obj := t.info.ObjectOf(id)
	v, ok := obj.(*types.Var)
	if !ok || v.Parent() == nil || v.Parent() == v.Pkg().Scope() {
		t.rej(id, "assignment to %s, not a local variable", id.Name)
	}
	t.checkType(id, v.Type())
	s, ok := t.slots[obj]
	if !ok {
		s = t.fresh()
		t.slots[obj] = s
	}
	return fmt.Sprintf("(some %d)", s)
}

func (t *translator) function(fd *ast.FuncDecl) string {
	t.slots = map[types.Object]int{}
	t.nslots = 0
	t.results = nil
	sig := t.info.Defs[fd.Name].Type().(*types.Signature)
	if sig.Variadic() {
		t.rej(fd, "variadic functions")
	}
	params := []string{}
	for _, fl := range fd.Type.Params.List {
		ty := t.info.TypeOf(fl.Type)
		t.checkType(fl, ty)
		if len(fl.Names) == 0 {
			params = append(params, fmt.Sprint(t.fresh()))
		}
		for _, id := range fl.Names {
			s := t.fresh()
			if obj := t.info.Defs[id]; obj != nil && id.Name != "_" {
				t.slots[obj] = s
			}
			params = append(params, fmt.Sprint(s))
		}
	}
	var pre []string
	if fd.Type.Results != nil {
		for _, fl := range fd.Type.Results.List {
			ty := t.info.TypeOf(fl.Type)
			t.checkType(fl, ty)
			for _, id := range fl.Names {
				s := t.fresh()
				if obj := t.info.Defs[id]; obj != nil && id.Name != "_" {
					t.slots[obj] = s
				}
				t.results = append(t.results, s)
				pre = append(pre, fmt.Sprintf("(.assign [some %d] [%s])", s, zero(ty)))
			}
		}
	}
	// Every other local gets its slot in source order (go/types: one object per
	// declared variable, so shadowing gives a new slot).
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, ok := t.info.Defs[id].(*types.Var); ok && id.Name != "_" {
				if _, seen := t.slots[v]; !seen {
					t.checkType(id, v.Type())
					t.slots[v] = t.fresh()
				}
			}
		}
		return true
	})
	if t.nslots > maxLocals {
		t.rej(fd, "function %s with more than %d parameters, results and locals (program size)", fd.Name.Name, maxLocals)
	}
	t.ownership(fd)
	body := append(pre, t.stmts(fd.Body.List)...)
	return fmt.Sprintf("  { name := \"%s\", params := [%s],\n    body := (.block [%s]) }",
		fd.Name.Name, strings.Join(params, ", "), strings.Join(body, ",\n      "))
}

// ownership computes which []int locals own their backing array (the type's
// comment): parameters never do; named results and locals do if every value
// assigned to them is fresh and every use is one of the admitted ones.
func (t *translator) ownership(fd *ast.FuncDecl) {
	t.owned = map[types.Object]bool{}
	params := map[types.Object]bool{}
	for _, fl := range fd.Type.Params.List {
		for _, id := range fl.Names {
			if obj := t.info.Defs[id]; obj != nil {
				params[obj] = true
			}
		}
	}
	cand := func(id *ast.Ident) types.Object {
		obj := t.info.ObjectOf(id)
		if v, ok := obj.(*types.Var); ok && isInts(v.Type()) && !params[obj] {
			return obj
		}
		return nil
	}
	bad := map[types.Object]bool{}
	allowed := map[*ast.Ident]bool{}
	ident := func(e ast.Expr) *ast.Ident { id, _ := ast.Unparen(e).(*ast.Ident); return id }
	isFresh := func(obj types.Object, e ast.Expr) bool {
		e = ast.Unparen(e)
		if id, ok := e.(*ast.Ident); ok {
			_, isNil := t.info.Uses[id].(*types.Nil)
			return isNil
		}
		if _, ok := e.(*ast.CompositeLit); ok {
			return true
		}
		if c, ok := e.(*ast.CallExpr); ok && t.builtin(c.Fun) == "append" {
			if a := ident(c.Args[0]); a != nil && t.info.ObjectOf(a) == obj {
				allowed[a] = true
				return true
			}
		}
		return false
	}
	assigned := func(lhs []ast.Expr, rhs []ast.Expr) {
		for i, l := range lhs {
			id := ident(l)
			if id == nil {
				continue
			}
			allowed[id] = true
			if obj := cand(id); obj != nil && (len(rhs) != len(lhs) || !isFresh(obj, rhs[i])) {
				bad[obj] = true
			}
		}
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			assigned(x.Lhs, x.Rhs)
		case *ast.ValueSpec:
			lhs := make([]ast.Expr, len(x.Names))
			for i, id := range x.Names {
				lhs[i] = id
			}
			if len(x.Values) > 0 {
				assigned(lhs, x.Values)
			} else {
				for _, id := range x.Names {
					allowed[id] = true
				}
			}
		case *ast.IndexExpr:
			if id := ident(x.X); id != nil {
				allowed[id] = true
			}
		case *ast.CallExpr:
			switch t.builtin(x.Fun) {
			case "len":
				if id := ident(x.Args[0]); id != nil {
					allowed[id] = true
				}
			case "append":
				if x.Ellipsis.IsValid() {
					if id := ident(x.Args[1]); id != nil {
						allowed[id] = true
					}
				}
			}
		case *ast.ReturnStmt:
			for _, r := range x.Results {
				if id := ident(r); id != nil {
					allowed[id] = true
				}
			}
		}
		return true
	})
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && !allowed[id] {
			if obj := cand(id); obj != nil {
				bad[obj] = true
			}
		}
		return true
	})
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if obj := cand(id); obj != nil && !bad[obj] {
				t.owned[obj] = true
			}
		}
		return true
	})
}

// ---- evaluation order

const (
	kCall  = 1
	kIndex = 2
	kSlice = 4
)

// kinds are the operations among {call, index, slice} that `e` contains.
func (t *translator) kinds(e ast.Expr) int {
	k := 0
	ast.Inspect(e, func(n ast.Node) bool {
		if x, ok := n.(ast.Expr); ok {
			if tv, ok := t.info.Types[x]; ok && tv.Value != nil {
				return false // a constant: evaluated by the compiler
			}
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if t.topFunc(x.Fun) != nil {
				k |= kCall
			}
		case *ast.IndexExpr:
			k |= kIndex
		case *ast.SliceExpr:
			k |= kSlice
		}
		return true
	})
	return k
}

// siblings rejects operands evaluated in an unspecified order when more than
// one of them contains a call, index or slice operation and those operations
// are of more than one kind: gc evaluates every call of an expression first
// (also one nested in another operand), so `f(a[i]) + a[j] + g()` panics in g
// before a[j] although a[j] comes first. Operations of one kind are
// indistinguishable in any order (a panic of one kind; calls are ordered by
// the spec).
func (t *translator) siblings(n ast.Node, es ...ast.Expr) {
	busy, union := 0, 0
	for _, e := range es {
		if e != nil {
			if k := t.kinds(e); k != 0 {
				busy++
				union |= k
			}
		}
	}
	if busy >= 2 && union != kCall && union != kIndex && union != kSlice {
		t.rej(n, "evaluation order: operands that mix calls, index and slice expressions (gc does not evaluate them in source order)")
	}
}

// ---- unknown capacities
//
// After an append that reallocates, a slice's capacity is the compiler's
// choice (README, Aliasing), so reslicing it beyond its length has no pinned
// outcome. The owned accumulators that append writes are never sliced; but a
// function may return one, and the caller could slice it. `mayAppended`
// computes, over the whole program, which variables and functions may hold or
// return such a slice (a fixpoint: owned locals; results of such functions;
// variables assigned from such expressions; parameters passed one at any call
// site), and a slice expression of such an operand is rejected.

func (t *translator) appendedExpr(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return t.inexact[t.info.ObjectOf(x)]
	case *ast.SliceExpr:
		return t.appendedExpr(x.X)
	case *ast.CallExpr:
		if f := t.topFunc(x.Fun); f != nil {
			return t.inexactFn[f]
		}
		return t.builtin(x.Fun) == "append"
	}
	return false
}

func (t *translator) mayAppended() {
	t.inexact = map[types.Object]bool{}
	t.inexactFn = map[types.Object]bool{}
	params := map[types.Object][]types.Object{}
	results := map[types.Object][]types.Object{}
	for _, fd := range t.decls {
		f := t.info.Defs[fd.Name]
		for _, fl := range fd.Type.Params.List {
			for _, id := range fl.Names {
				params[f] = append(params[f], t.info.Defs[id])
			}
			if len(fl.Names) == 0 {
				params[f] = append(params[f], nil)
			}
		}
		if fd.Type.Results != nil {
			for _, fl := range fd.Type.Results.List {
				for _, id := range fl.Names {
					results[f] = append(results[f], t.info.Defs[id])
				}
			}
		}
	}
	mark := func(m map[types.Object]bool, o types.Object, changed *bool) {
		if o != nil && !m[o] {
			m[o] = true
			*changed = true
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range t.decls {
			self := t.info.Defs[fd.Name]
			assign := func(lhs []ast.Expr, rhs []ast.Expr) {
				if len(lhs) > 1 && len(rhs) == 1 {
					if t.appendedExpr(rhs[0]) {
						for _, l := range lhs {
							if id, ok := ast.Unparen(l).(*ast.Ident); ok {
								mark(t.inexact, t.info.ObjectOf(id), &changed)
							}
						}
					}
					return
				}
				for i, l := range lhs {
					if id, ok := ast.Unparen(l).(*ast.Ident); ok && i < len(rhs) && t.appendedExpr(rhs[i]) {
						mark(t.inexact, t.info.ObjectOf(id), &changed)
					}
				}
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.AssignStmt:
					assign(x.Lhs, x.Rhs)
				case *ast.ValueSpec:
					lhs := make([]ast.Expr, len(x.Names))
					for i, id := range x.Names {
						lhs[i] = id
					}
					assign(lhs, x.Values)
				case *ast.CallExpr:
					if f := t.topFunc(x.Fun); f != nil {
						for i, a := range x.Args {
							if i < len(params[f]) && t.appendedExpr(a) {
								mark(t.inexact, params[f][i], &changed)
							}
						}
					}
				case *ast.ReturnStmt:
					for _, r := range x.Results {
						if t.appendedExpr(r) {
							mark(t.inexactFn, self, &changed)
						}
					}
					if len(x.Results) == 0 {
						for _, r := range results[self] {
							if t.inexact[r] {
								mark(t.inexactFn, self, &changed)
							}
						}
					}
				}
				return true
			})
		}
	}
}
