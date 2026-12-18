// expect-reject: shadows a predeclared identifier
package main

// A package-level len would replace the builtin for the whole package.
func len(xs []int) int { return 7 }

func f(xs []int) int { return len(xs) }
