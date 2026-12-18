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

// lhlfuncs: the oracle's list of a program's functions (`../oracle.py`).
//
//	lhlfuncs FILE.go    one name per line: every top-level function declaration
//	                    of the file without receiver or type parameters, except
//	                    `_` and `init` (which cannot be referenced)
//
// The file is read with go/parser from the pinned toolchain, so declarations
// are found as gc finds them, whatever their layout (indentation, a signature
// split across lines, several on one line) and never inside a comment or a
// string. A syntax error exits 1 (an oracle error).
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
)

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: lhlfuncs FILE.go")
		os.Exit(2)
	}
	f, err := parser.ParseFile(token.NewFileSet(), os.Args[1], nil, parser.SkipObjectResolution)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	for _, d := range f.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok || fd.Recv != nil || fd.Type.TypeParams != nil {
			continue
		}
		if n := fd.Name.Name; n != "_" && n != "init" {
			fmt.Println(n)
		}
	}
}
