// expect-reject: slicing a slice that may come from append
package main

func build() []int {
	var out []int
	out = append(out, 1)
	return out
}

func pass(xs []int) []int { return xs }

// cap(build()) is 1 or 4 depending on escape analysis: whether [0:3] panics is
// the compiler's choice.
func f() []int { return pass(build())[0:3] }
