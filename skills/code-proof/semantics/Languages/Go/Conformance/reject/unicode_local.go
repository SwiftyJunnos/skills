// expect-reject: non-ASCII identifier
package main

func f(x int) int {
	δ := x + 1
	return δ
}
