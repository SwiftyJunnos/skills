// int is 64-bit two's complement and wraps on overflow (no panic); constants
// are folded exactly by the compiler; comparisons and boolean operators.
package main

func add(a, b int) int { return a + b }
func sub(a, b int) int { return a - b }
func mul(a, b int) int { return a * b }
func neg(a int) int    { return -a }
func pos(a int) int    { return +a }

func cmp(a, b int) (lt, le, gt, ge, eq, ne bool) {
	return a < b, a <= b, a > b, a >= b, a == b, a != b
}

func logic(p, q bool) (bool, bool, bool, bool, bool) {
	return p && q, p || q, !p, p == q, p != q
}

func consts() (int, int, int, bool) {
	const big = 1 << 62
	const k = 3*big/big - 7
	return big + (big - 1), k, -9223372036854775807 - 1, big > 0
}

func compound(a, b int) int {
	a += b
	a *= 3
	a -= b
	a++
	b--
	return a*10 + b
}

func mins(a, b, c int) (int, int, int) {
	return min(a, b), min(a, b, c), min(c)
}

func poly(x int) int { return x*x*x - 2*x*x + 5*x - 11 }

// lhl-case: add [9223372036854775807, 1]
// lhl-case: add [-9223372036854775808, -1]
// lhl-case: add [-9223372036854775808, -9223372036854775808]
// lhl-case: add [40, 2]
// lhl-case: sub [-9223372036854775808, 1]
// lhl-case: sub [9223372036854775807, -1]
// lhl-case: sub [0, -9223372036854775808]
// lhl-case: sub [5, 7]
// lhl-case: mul [4294967296, 4294967296]
// lhl-case: mul [-9223372036854775808, -1]
// lhl-case: mul [3037000500, 3037000500]
// lhl-case: mul [-7, 6]
// lhl-case: neg [-9223372036854775808]
// lhl-case: neg [9223372036854775807]
// lhl-case: neg [0]
// lhl-case: pos [-3]
// lhl-case: cmp [1, 2]
// lhl-case: cmp [2, 2]
// lhl-case: cmp [-9223372036854775808, 9223372036854775807]
// lhl-case: logic [true, false]
// lhl-case: logic [false, false]
// lhl-case: logic [true, true]
// lhl-case: consts []
// lhl-case: compound [3, 4]
// lhl-case: compound [9223372036854775807, 1]
// lhl-case: mins [3, -2, 5]
// lhl-case: mins [-9223372036854775808, 0, 9223372036854775807]
// lhl-case: poly [3]
// lhl-case: poly [2097152]
// lhl-case: poly [-9223372036854775808]
