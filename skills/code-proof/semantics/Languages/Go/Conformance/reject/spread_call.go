// expect-reject: it has 2 results
package main

func two() (int, int) { return 1, 2 }

func add(a, b int) int { return a + b }

// f(g()) passes g's results as f's arguments.
func f() int { return add(two()) }
