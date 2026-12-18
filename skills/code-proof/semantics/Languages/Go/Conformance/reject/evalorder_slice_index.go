// expect-reject: evaluation order
package main

func f(xs []int, i, j int) int { return len(xs[i:]) + xs[j] }
