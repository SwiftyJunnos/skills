// expect-reject: evaluation order
package main

func g() int { panic("g") }

// gc calls g before evaluating xs[i]: the panic is g's, not the index's.
func f(xs []int, i int) int { return xs[i] + g() }
