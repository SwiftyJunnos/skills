// expect-reject: call of something other than a top-level function or a builtin
package main

// A conversion is a call of a type; non-constant conversions are not in the slice.
func f(x int) int { return int(x) }
