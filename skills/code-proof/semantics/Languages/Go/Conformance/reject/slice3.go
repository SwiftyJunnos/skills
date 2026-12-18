// expect-reject: three-index slice expressions
package main

func f(xs []int) []int { return xs[0:1:1] }
