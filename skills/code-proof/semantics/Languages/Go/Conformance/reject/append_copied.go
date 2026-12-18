// expect-reject: append other than x = append(x, ...) on a local slice that owns its array
package main

func f() []int {
	out := []int{1}
	alias := out
	out = append(out, 2)
	return alias
}
