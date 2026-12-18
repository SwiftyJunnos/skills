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
	"go/constant"
	"go/token"
	"go/types"
	"strings"
)

func (t *translator) stmts(ss []ast.Stmt) []string {
	out := []string{}
	for _, s := range ss {
		out = append(out, t.stmt(s))
	}
	return out
}

func (t *translator) block(ss []ast.Stmt) string {
	return "(.block [" + strings.Join(t.stmts(ss), ", ") + "])"
}

func (t *translator) list(es []ast.Expr) string {
	out := []string{}
	for _, e := range es {
		out = append(out, t.expr(e))
	}
	return "[" + strings.Join(out, ", ") + "]"
}

// targets of an assignment: local variables or _.
func (t *translator) targets(lhs []ast.Expr) string {
	out := []string{}
	for _, l := range lhs {
		id, ok := ast.Unparen(l).(*ast.Ident)
		if !ok {
			t.rej(l, "assignment to %T (only to local variables; slice elements are never written)", l)
		}
		out = append(out, t.slot(id))
	}
	return "[" + strings.Join(out, ", ") + "]"
}

// multiCall is the top-level call `e` makes when it is the single right-hand
// side of an n-ary assignment (n > 1).
func (t *translator) multiCall(lhs []ast.Expr, rhs []ast.Expr) (string, bool) {
	if len(lhs) <= 1 || len(rhs) != 1 {
		return "", false
	}
	c, ok := ast.Unparen(rhs[0]).(*ast.CallExpr)
	if !ok || t.topFunc(c.Fun) == nil {
		t.rej(rhs[0], "multi-value assignment from something other than a call of a top-level function")
	}
	t.siblings(c, c.Args...)
	return fmt.Sprintf("(.assignCall %s \"%s\" %s)", t.targets(lhs), t.topFunc(c.Fun).Name(), t.list(c.Args)), true
}

func (t *translator) assign(s *ast.AssignStmt) string {
	switch s.Tok {
	case token.ASSIGN, token.DEFINE:
		if out, ok := t.multiCall(s.Lhs, s.Rhs); ok {
			return out
		}
		if out, ok := t.appendStmt(s); ok {
			return out
		}
		t.siblings(s, s.Rhs...)
		return fmt.Sprintf("(.assign %s %s)", t.targets(s.Lhs), t.list(s.Rhs))
	case token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN:
		op := map[token.Token]string{token.ADD_ASSIGN: "add", token.SUB_ASSIGN: "sub", token.MUL_ASSIGN: "mul"}[s.Tok]
		id, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident)
		if !ok || !isInt(t.info.TypeOf(s.Lhs[0])) {
			t.rej(s, "%s on something other than a local int", s.Tok)
		}
		x := t.slot(id)
		return fmt.Sprintf("(.assign [%s] [(.bin .%s %s %s)])", x, op, t.expr(id), t.expr(s.Rhs[0]))
	}
	t.rej(s, "assignment operator %s", s.Tok)
	return ""
}

// appendStmt translates `x = append(x, ...)` on a local x that owns its
// backing array (trans.go, `ownership`), the only admitted append.
func (t *translator) appendStmt(s *ast.AssignStmt) (string, bool) {
	if s.Tok != token.ASSIGN || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
		return "", false
	}
	c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if !ok || t.builtin(c.Fun) != "append" {
		return "", false
	}
	x, ok1 := ast.Unparen(s.Lhs[0]).(*ast.Ident)
	a, ok2 := ast.Unparen(c.Args[0]).(*ast.Ident)
	if !ok1 || !ok2 || t.info.ObjectOf(x) != t.info.ObjectOf(a) || !t.owned[t.info.ObjectOf(x)] {
		t.rej(c, "append other than x = append(x, ...) on a local slice that owns its array (README, Aliasing)")
	}
	t.siblings(c, c.Args...)
	if c.Ellipsis.IsValid() {
		return fmt.Sprintf("(.assign [%s] [(.appendSpread %s %s)])", t.slot(x), t.expr(a), t.expr(c.Args[1])), true
	}
	return fmt.Sprintf("(.assign [%s] [(.append %s %s)])", t.slot(x), t.expr(a), t.list(c.Args[1:])), true
}

func (t *translator) stmt(s ast.Stmt) string {
	switch x := s.(type) {
	case *ast.EmptyStmt:
		return ".skip"
	case *ast.BlockStmt:
		return t.block(x.List)
	case *ast.AssignStmt:
		return t.assign(x)
	case *ast.IncDecStmt:
		id, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok || !isInt(t.info.TypeOf(x.X)) {
			t.rej(x, "%s on something other than a local int", x.Tok)
		}
		op := map[token.Token]string{token.INC: "add", token.DEC: "sub"}[x.Tok]
		return fmt.Sprintf("(.assign [%s] [(.bin .%s %s (.const (.int 1)))])", t.slot(id), op, t.expr(id))
	case *ast.DeclStmt:
		g := x.Decl.(*ast.GenDecl)
		switch g.Tok {
		case token.CONST:
			return ".skip" // constants are folded where they are used
		case token.VAR:
		default:
			t.rej(g, "declarations of %s", g.Tok)
		}
		out := []string{}
		for _, sp := range g.Specs {
			vs := sp.(*ast.ValueSpec)
			lhs := make([]ast.Expr, len(vs.Names))
			for i, id := range vs.Names {
				lhs[i] = id
			}
			if len(vs.Values) == 0 {
				for _, id := range vs.Names {
					out = append(out, fmt.Sprintf("(.assign [%s] [%s])", t.slot(id), zero(t.info.ObjectOf(id).Type())))
				}
				continue
			}
			if m, ok := t.multiCall(lhs, vs.Values); ok {
				out = append(out, m)
				continue
			}
			t.siblings(vs, vs.Values...)
			out = append(out, fmt.Sprintf("(.assign %s %s)", t.targets(lhs), t.list(vs.Values)))
		}
		return "(.block [" + strings.Join(out, ", ") + "])"
	case *ast.ExprStmt:
		c, ok := ast.Unparen(x.X).(*ast.CallExpr)
		if !ok {
			t.rej(x, "expression statement other than a call")
		}
		if t.builtin(c.Fun) == "panic" {
			if tv := t.info.Types[c.Args[0]]; tv.Value == nil {
				t.rej(c, "panic of a non-constant value")
			}
			return ".panic"
		}
		f := t.topFunc(c.Fun)
		if f == nil {
			t.rej(c, "call statement of something other than a top-level function")
		}
		t.siblings(c, c.Args...)
		return fmt.Sprintf("(.callStmt \"%s\" %s)", f.Name(), t.list(c.Args))
	case *ast.ReturnStmt:
		if len(x.Results) == 0 {
			rs := []string{}
			for _, s := range t.results {
				rs = append(rs, fmt.Sprintf("(.var %d)", s))
			}
			return "(.ret [" + strings.Join(rs, ", ") + "])"
		}
		if len(x.Results) == 1 {
			if c, ok := ast.Unparen(x.Results[0]).(*ast.CallExpr); ok && t.topFunc(c.Fun) != nil {
				if t.topFunc(c.Fun).Type().(*types.Signature).Results().Len() != 1 {
					t.rej(x, "return of a multi-valued call")
				}
			}
		}
		t.siblings(x, x.Results...)
		return "(.ret " + t.list(x.Results) + ")"
	case *ast.IfStmt:
		els := ".skip"
		if x.Else != nil {
			els = t.stmt(x.Else)
		}
		out := fmt.Sprintf("(.ite %s %s %s)", t.expr(x.Cond), t.block(x.Body.List), els)
		if x.Init != nil {
			out = fmt.Sprintf("(.block [%s, %s])", t.stmt(x.Init), out)
		}
		return out
	case *ast.ForStmt:
		cond, post := "none", ".skip"
		if x.Cond != nil {
			cond = "(some " + t.expr(x.Cond) + ")"
		}
		if x.Post != nil {
			post = t.stmt(x.Post)
		}
		out := fmt.Sprintf("(.loop %s %s %s)", cond, post, t.block(x.Body.List))
		if x.Init != nil {
			// Go 1.22+: each iteration has its own copy of the loop variable;
			// without closures or pointers, unobservable.
			out = fmt.Sprintf("(.block [%s, %s])", t.stmt(x.Init), out)
		}
		return out
	case *ast.BranchStmt:
		if x.Tok == token.BREAK {
			return ".brk"
		}
		return ".cont"
	}
	t.rej(s, "statement %T", s)
	return ""
}

func lean_int(v constant.Value) string {
	s := v.ExactString()
	if strings.HasPrefix(s, "-") {
		return "(" + s + ")"
	}
	return s
}

var binops = map[token.Token]string{
	token.ADD: "add", token.SUB: "sub", token.MUL: "mul",
	token.LSS: "lt", token.LEQ: "le", token.GTR: "gt", token.GEQ: "ge",
	token.EQL: "eq", token.NEQ: "ne",
}

func (t *translator) expr(e ast.Expr) string {
	tv := t.info.Types[e]
	if tv.Value != nil {
		// A constant expression, folded exactly by go/types (the compiler's own
		// arithmetic); its type is int or bool after defaulting.
		switch {
		case tv.Value.Kind() == constant.Bool:
			return fmt.Sprintf("(.const (.bool %v))", constant.BoolVal(tv.Value))
		case tv.Value.Kind() == constant.Int && (isInt(tv.Type) || types.Identical(tv.Type, types.Typ[types.UntypedInt])):
			// int's range on the pinned target; go/types rejects an
			// overflowing typed constant already, this keeps the emitted value
			// the value whatever the context.
			if _, exact := constant.Int64Val(tv.Value); !exact {
				t.rej(e, "integer constant %s outside int's range", tv.Value.ExactString())
			}
			return "(.const (.int " + lean_int(tv.Value) + "))"
		}
		t.rej(e, "constant of type %s", tv.Type)
	}
	if id, ok := e.(*ast.Ident); ok {
		if _, isNil := t.info.Uses[id].(*types.Nil); isNil {
			return nilSlice // typed by its context: []int (checked there)
		}
	}
	if tv.Type != nil && !tv.IsVoid() {
		if _, isTuple := tv.Type.(*types.Tuple); !isTuple {
			t.checkType(e, tv.Type)
		}
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		return t.expr(x.X)
	case *ast.Ident:
		if _, ok := t.info.Uses[x].(*types.Nil); ok {
			return nilSlice
		}
		obj, ok := t.info.Uses[x].(*types.Var)
		if !ok {
			t.rej(x, "use of %s as a value", x.Name)
		}
		s, ok := t.slots[obj]
		if !ok {
			t.rej(x, "use of %s, not a local variable", x.Name)
		}
		return fmt.Sprintf("(.var %d)", s)
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND:
			return fmt.Sprintf("(.and %s %s)", t.expr(x.X), t.expr(x.Y))
		case token.LOR:
			return fmt.Sprintf("(.or %s %s)", t.expr(x.X), t.expr(x.Y))
		}
		op, ok := binops[x.Op]
		if !ok {
			t.rej(x, "operator %s", x.Op)
		}
		if isInts(t.info.TypeOf(x.X)) || isInts(t.info.TypeOf(x.Y)) {
			t.rej(x, "comparison of a slice with nil")
		}
		t.siblings(x, x.X, x.Y)
		return fmt.Sprintf("(.bin .%s %s %s)", op, t.expr(x.X), t.expr(x.Y))
	case *ast.UnaryExpr:
		switch x.Op {
		case token.SUB:
			return fmt.Sprintf("(.un .neg %s)", t.expr(x.X))
		case token.ADD:
			return t.expr(x.X)
		case token.NOT:
			return fmt.Sprintf("(.un .not %s)", t.expr(x.X))
		}
		t.rej(x, "unary operator %s", x.Op)
	case *ast.CompositeLit:
		if !isInts(t.info.TypeOf(x)) {
			t.rej(x, "composite literal of type %s", t.info.TypeOf(x))
		}
		t.siblings(x, x.Elts...)
		return "(.mkSlice " + t.list(x.Elts) + ")"
	case *ast.IndexExpr:
		if !isInts(t.info.TypeOf(x.X)) {
			t.rej(x, "indexing of %s", t.info.TypeOf(x.X))
		}
		t.siblings(x, x.X, x.Index)
		return fmt.Sprintf("(.index %s %s)", t.expr(x.X), t.expr(x.Index))
	case *ast.SliceExpr:
		if x.Slice3 {
			t.rej(x, "three-index slice expressions")
		}
		if !isInts(t.info.TypeOf(x.X)) {
			t.rej(x, "slicing of %s", t.info.TypeOf(x.X))
		}
		if t.appendedExpr(x.X) {
			t.rej(x, "slicing a slice that may come from append (its capacity is the compiler's choice)")
		}
		t.siblings(x, x.X, x.Low, x.High)
		opt := func(b ast.Expr) string {
			if b == nil {
				return "none"
			}
			return "(some " + t.expr(b) + ")"
		}
		return fmt.Sprintf("(.slice %s %s %s)", t.expr(x.X), opt(x.Low), opt(x.High))
	case *ast.CallExpr:
		return t.call(x)
	}
	t.rej(e, "expression %T", e)
	return ""
}

func (t *translator) call(c *ast.CallExpr) string {
	if f := t.topFunc(c.Fun); f != nil {
		if f.Type().(*types.Signature).Results().Len() != 1 {
			t.rej(c, "a call of %s in an expression (it has %d results)", f.Name(),
				f.Type().(*types.Signature).Results().Len())
		}
		t.siblings(c, c.Args...)
		return fmt.Sprintf("(.call \"%s\" %s)", f.Name(), t.list(c.Args))
	}
	switch b := t.builtin(c.Fun); b {
	case "len":
		if !isInts(t.info.TypeOf(c.Args[0])) {
			t.rej(c, "len of %s", t.info.TypeOf(c.Args[0]))
		}
		return "(.len " + t.expr(c.Args[0]) + ")"
	case "min":
		for _, a := range c.Args {
			if !isInt(t.info.TypeOf(a)) {
				t.rej(c, "min of %s", t.info.TypeOf(a))
			}
		}
		t.siblings(c, c.Args...)
		return "(.min " + t.list(c.Args) + ")"
	case "append":
		t.rej(c, "append other than x = append(x, ...) on a local slice that owns its array (README, Aliasing)")
	case "":
		t.rej(c, "call of something other than a top-level function or a builtin")
	default:
		t.rej(c, "builtin %s", b)
	}
	return ""
}
