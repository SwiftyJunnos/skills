// expect-reject: labels
package main

func f(n int) int {
outer:
	for i := 0; i < n; i++ {
		for {
			break outer
		}
	}
	return n
}
