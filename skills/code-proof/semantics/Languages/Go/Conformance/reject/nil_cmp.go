// expect-reject: comparison of a slice with nil
package main

func f(xs []int) bool { return xs == nil }
