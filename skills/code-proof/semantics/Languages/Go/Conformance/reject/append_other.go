// expect-reject: append other than x = append(x, ...) on a local slice that owns its array
package main

// y and out share one array when it has spare capacity.
func f() []int {
	var out []int
	out = append(out, 1)
	y := append(out, 2)
	return y
}
