// expect-reject: range loops
package main

func f(xs []int) (s int) {
	for _, x := range xs {
		s += x
	}
	return
}
