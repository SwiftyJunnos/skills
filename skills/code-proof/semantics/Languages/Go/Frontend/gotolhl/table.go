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

// The classification of the pinned toolchain's whole Go AST (FEATURES.md lists
// the same table; Conformance/features_test.py checks both against the kinds
// `gotolhl --kinds` obtains from go/ast, go/token and go/types by program).
//
// Keys: `node:<T>` for each go/ast type implementing ast.Node, `op:<tok>` for
// each go/token operator, `id:<name>` for each predeclared identifier
// (types.Universe).

const (
	modelled   = "modelled"
	structural = "structural"
	pattern    = "pattern"
	rejected   = "rejected"
)

type verdict struct{ kind, reason string }

func rej(reason string) verdict { return verdict{rejected, reason} }

var table = map[string]verdict{
	// ---- nodes: structure
	"node:File":         {structural, "one file, package main, top-level functions only"},
	"node:FuncDecl":     {pattern, "a top-level function without receiver or type parameters, not recursive, call chains of at most 64 functions, not main or init, not named like a predeclared identifier or lhl..."},
	"node:FuncType":     {pattern, "parameter and result types int, bool, []int"},
	"node:FieldList":    {structural, "parameters and results"},
	"node:Field":        {pattern, "a parameter or result of type int, bool or []int"},
	"node:Ident":        {pattern, "a local variable, a top-level function as callee, a constant, nil, or a predeclared identifier of the slice; ASCII names only ([A-Za-z_][A-Za-z0-9_]*), others are rejected"},
	"node:BlockStmt":    {modelled, "a block"},
	"node:Comment":      {pattern, "a comment; compiler directives (//go:, //line) are rejected"},
	"node:CommentGroup": {pattern, "comments; compiler directives (//go:, //line) are rejected"},
	"node:Directive":    rej("compiler directives"),
	"node:Package":      rej("package-level type-checking units (not produced for one file)"),
	"node:GenDecl":      {pattern, "var and const declarations inside a function"},
	"node:ValueSpec":    {pattern, "var x T, var x = e, var a, b = f(), const c = e"},
	"node:DeclStmt":     {pattern, "a var or const declaration"},
	"node:ImportSpec":   rej("imports"),
	"node:TypeSpec":     rej("type declarations"),
	"node:BadDecl":      rej("syntax errors"),
	"node:BadExpr":      rej("syntax errors"),
	"node:BadStmt":      rej("syntax errors"),
	// ---- nodes: statements
	"node:AssignStmt":     {pattern, "=, :=, +=, -=, *= to local variables and _"},
	"node:IncDecStmt":     {pattern, "x++ and x-- on a local int"},
	"node:ExprStmt":       {pattern, "a call of a top-level function, or panic(constant)"},
	"node:ReturnStmt":     {pattern, "return of values, or a bare return of named results; not of a multi-valued call"},
	"node:IfStmt":         {modelled, "if, with an init statement and else"},
	"node:ForStmt":        {modelled, "for init; cond; post and for cond and for {}"},
	"node:BranchStmt":     {pattern, "break and continue without labels"},
	"node:EmptyStmt":      {structural, "no effect"},
	"node:LabeledStmt":    rej("labels"),
	"node:RangeStmt":      rej("range loops"),
	"node:SwitchStmt":     rej("switch"),
	"node:TypeSwitchStmt": rej("type switches"),
	"node:CaseClause":     rej("switch"),
	"node:SelectStmt":     rej("select"),
	"node:CommClause":     rej("select"),
	"node:SendStmt":       rej("channels"),
	"node:GoStmt":         rej("goroutines"),
	"node:DeferStmt":      rej("defer"),
	// ---- nodes: expressions
	"node:BasicLit":       {pattern, "integer literals in any base (raw token checked; float, imaginary and rune literals rejected), folded by go/types; a string only as panic's argument"},
	"node:BinaryExpr":     {pattern, "the operators classified below"},
	"node:UnaryExpr":      {pattern, "the operators classified below"},
	"node:ParenExpr":      {structural, "grouping"},
	"node:CallExpr":       {pattern, "a call of a top-level function or of len, min, append, panic"},
	"node:IndexExpr":      {pattern, "s[i] on a []int, read only"},
	"node:SliceExpr":      {pattern, "s[lo:hi] on a []int (two-index form)"},
	"node:CompositeLit":   {pattern, "[]int{e, ...} without keys"},
	"node:ArrayType":      {pattern, "the type []int (no arrays)"},
	"node:Ellipsis":       {pattern, "append(s, t...)"},
	"node:KeyValueExpr":   rej("keyed composite literals"),
	"node:FuncLit":        rej("function literals (closures)"),
	"node:SelectorExpr":   rej("selectors (fields, methods, packages)"),
	"node:StarExpr":       rej("pointers"),
	"node:TypeAssertExpr": rej("type assertions"),
	"node:IndexListExpr":  rej("generics"),
	"node:MapType":        rej("maps"),
	"node:ChanType":       rej("channels"),
	"node:StructType":     rej("structs"),
	"node:InterfaceType":  rej("interfaces"),

	// ---- operators
	"op:+":   {modelled, "int addition, wrapping (also unary +)"},
	"op:-":   {modelled, "int subtraction and negation, wrapping"},
	"op:*":   {modelled, "int multiplication, wrapping"},
	"op:/":   rej("division"),
	"op:%":   rej("remainder"),
	"op:&":   rej("bitwise operators"),
	"op:|":   rej("bitwise operators"),
	"op:^":   rej("bitwise operators"),
	"op:<<":  rej("shifts"),
	"op:>>":  rej("shifts"),
	"op:&^":  rej("bitwise operators"),
	"op:+=":  {modelled, "x = x + e on a local int"},
	"op:-=":  {modelled, "x = x - e on a local int"},
	"op:*=":  {modelled, "x = x * e on a local int"},
	"op:/=":  rej("division"),
	"op:%=":  rej("remainder"),
	"op:&=":  rej("bitwise operators"),
	"op:|=":  rej("bitwise operators"),
	"op:^=":  rej("bitwise operators"),
	"op:<<=": rej("shifts"),
	"op:>>=": rej("shifts"),
	"op:&^=": rej("bitwise operators"),
	"op:&&":  {modelled, "short-circuit and"},
	"op:||":  {modelled, "short-circuit or"},
	"op:<-":  rej("channels"),
	"op:++":  {modelled, "x = x + 1 on a local int"},
	"op:--":  {modelled, "x = x - 1 on a local int"},
	"op:==":  {pattern, "on int and bool (slices compare only to nil: rejected)"},
	"op:!=":  {pattern, "on int and bool (slices compare only to nil: rejected)"},
	"op:<":   {modelled, "on int"},
	"op:>":   {modelled, "on int"},
	"op:<=":  {modelled, "on int"},
	"op:>=":  {modelled, "on int"},
	"op:=":   {pattern, "assignment to local variables and _"},
	"op::=":  {pattern, "short variable declaration"},
	"op:!":   {modelled, "bool negation"},
	"op:...": {pattern, "append(s, t...)"},
	"op:(":   {structural, "punctuation"},
	"op:)":   {structural, "punctuation"},
	"op:[":   {structural, "punctuation"},
	"op:]":   {structural, "punctuation"},
	"op:{":   {structural, "punctuation"},
	"op:}":   {structural, "punctuation"},
	"op:,":   {structural, "punctuation"},
	"op:;":   {structural, "punctuation"},
	"op:.":   rej("selectors (fields, methods, packages)"),
	"op::":   {pattern, "the two-index slice expression"},
	"op:~":   rej("generics"),

	// ---- predeclared identifiers
	"id:int":        {modelled, "64-bit two's complement, wrapping"},
	"id:bool":       {modelled, "true and false"},
	"id:true":       {modelled, "constant"},
	"id:false":      {modelled, "constant"},
	"id:nil":        {pattern, "the nil []int (no == nil comparison)"},
	"id:len":        {modelled, "len of a []int"},
	"id:min":        {modelled, "min of ints"},
	"id:append":     {pattern, "x = append(x, ...) on an owned local (README, Aliasing)"},
	"id:panic":      {pattern, "panic(constant) as a statement"},
	"id:any":        rej("interfaces"),
	"id:byte":       rej("integer types other than int"),
	"id:cap":        rej("cap (capacity after append is the compiler's choice)"),
	"id:clear":      rej("clear"),
	"id:close":      rej("channels"),
	"id:comparable": rej("generics"),
	"id:complex":    rej("complex numbers"),
	"id:complex128": rej("complex numbers"),
	"id:complex64":  rej("complex numbers"),
	"id:copy":       rej("copy (writes into a backing array)"),
	"id:delete":     rej("maps"),
	"id:error":      rej("interfaces"),
	"id:float32":    rej("floating point"),
	"id:float64":    rej("floating point"),
	"id:imag":       rej("complex numbers"),
	"id:int16":      rej("integer types other than int"),
	"id:int32":      rej("integer types other than int"),
	"id:int64":      rej("integer types other than int"),
	"id:int8":       rej("integer types other than int"),
	"id:iota":       rej("iota"),
	"id:make":       rej("make"),
	"id:max":        rej("max"),
	"id:new":        rej("pointers"),
	"id:print":      rej("output (print, println)"),
	"id:println":    rej("output (print, println)"),
	"id:real":       rej("complex numbers"),
	"id:recover":    rej("recover"),
	"id:rune":       rej("integer types other than int"),
	"id:string":     rej("strings"),
	"id:uint":       rej("integer types other than int"),
	"id:uint16":     rej("integer types other than int"),
	"id:uint32":     rej("integer types other than int"),
	"id:uint64":     rej("integer types other than int"),
	"id:uint8":      rej("integer types other than int"),
	"id:uintptr":    rej("integer types other than int"),
}
