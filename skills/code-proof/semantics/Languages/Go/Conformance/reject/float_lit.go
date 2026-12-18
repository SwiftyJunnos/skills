// expect-reject: floating-point literals
package main

// 2.0 is an integer-valued untyped constant, assignable to int: still rejected
// on its raw token.
func f() int { return 2.0 }
