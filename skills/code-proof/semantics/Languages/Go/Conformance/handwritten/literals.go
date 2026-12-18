// Integer literals in every base and with separators, and constant
// expressions with intermediate values beyond int's range (folded exactly by
// the compiler; only the final value must fit).
package main

func lits() (int, int, int, int, int, int) {
	return 0x7fffffffffffffff, -0x8000000000000000, 0o777, 0b1011, 1_000_000, 0777
}

func folded(x int) (int, int) {
	return x + 1<<70>>69, x - (1<<64-1)/(1<<1) - 1
}

// lhl-case: lits []
// lhl-case: folded [1]
// lhl-case: folded [-9223372036854775808]
