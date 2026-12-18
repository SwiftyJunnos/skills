// Locals and parameters named like predeclared identifiers (len, min, true)
// and functions named like the harness's imports (json): scoped to the
// program, they cannot reach the oracle's harness (its names all start with
// lhl, reserved by the frontend) or the builtins of other functions.
package main

func f(len int, min []int) (int, int) {
	true := len > 3
	if true {
		return len, 1
	}
	return len + 1, 0
}

func json(x int) int { return x * 2 }

func g(x int) int { return json(x) }

// lhl-case: f [5, [1]]
// lhl-case: f [2, []]
// lhl-case: g [21]
