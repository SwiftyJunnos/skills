// expect-reject: non-ASCII identifier
package main

func f(x int) int {
	x٣ := x + 1
	return x٣
}
