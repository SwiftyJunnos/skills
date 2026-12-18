// expect-reject: append other than x = append(x, ...) on a local slice that owns its array
package main

// w shares xs's array: append(w, 9) overwrites xs[1] (aliasing).
func f(xs []int) int {
	w := xs[0:1]
	w = append(w, 9)
	return xs[1] + w[0]
}
