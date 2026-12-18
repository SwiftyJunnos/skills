// expect-reject: go vet
package main

func f(a int) int { return a + "x" }
