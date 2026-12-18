// Declarations in layouts gofmt would rewrite, all accepted by gc: an indented
// declaration, a signature split across lines, two declarations on one line,
// and function-looking text in a block comment and in a raw string. The
// oracle finds the functions as go/parser does (oracle/lhlfuncs), so every
// one is reachable and nothing in the comment or the string is.
package main

  func indented(x int) int { return x + 1 }

func
split(
	x int,
) (int,
	bool) {
	return x * 2, x < 0
}

func one() int { return 1 }; func two() int { return one() + 1 }

/*
func absent() int { return 9 }
*/

func raw(x int) int {
	if x < 0 {
		panic(`
func ghost() int { return 0 }`)
	}
	return x
}

// lhl-case: indented [41]
// lhl-case: split [-3]
// lhl-case: one []
// lhl-case: two []
// lhl-case: raw [5]
// lhl-case: raw [-1]
