// expect-reject: append other than x = append(x, ...) on a local slice that owns its array
package main

// A parameter shares its array with the caller: an append within its capacity
// would write into the caller's array.
func f(xs []int) []int {
	xs = append(xs, 1)
	return xs
}
