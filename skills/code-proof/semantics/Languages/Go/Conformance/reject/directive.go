// expect-reject: compiler directives
package main

//go:noinline
func f(a int) int { return a }
