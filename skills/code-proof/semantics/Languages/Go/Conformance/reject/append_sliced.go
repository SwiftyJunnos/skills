// expect-reject: append other than x = append(x, ...) on a local slice that owns its array
package main

// Slicing an owned accumulator exposes its array to a second slice.
func f() int {
	var out []int
	out = append(out, 1, 2)
	w := out[0:1]
	out = append(out, 3)
	return w[0]
}
