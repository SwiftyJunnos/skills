// expect-reject: evaluation order
package main

func id(x int) int { return x }

func f(xs []int, i int) []int { return []int{xs[i], id(i)} }
