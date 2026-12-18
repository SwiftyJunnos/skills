// expect-reject: cap (capacity after append is the compiler's choice)
package main

func f(xs []int) int { return cap(xs) }
