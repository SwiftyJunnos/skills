// expect-reject: assignment to *ast.IndexExpr
package main

func f(xs []int) []int {
	xs[0] = 1
	return xs
}
