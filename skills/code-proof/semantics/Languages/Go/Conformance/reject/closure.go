// expect-reject: function literals (closures)
package main

func f(a int) int {
	g := func() int { return a }
	return g()
}
