// expect-reject: panic of a non-constant value
package main

func f(a int) {
	if a > 0 {
		panic(a)
	}
}
