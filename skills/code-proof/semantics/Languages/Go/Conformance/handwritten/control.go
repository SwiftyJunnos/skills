// Control flow: if/else chains with init statements, the three for forms,
// break and continue (continue runs the post statement), block scoping and
// shadowing, calls as statements and in expressions, short-circuit evaluation.
package main

func classify(x int) int {
	if y := x * 2; y < 0 {
		return -1
	} else if y == 0 {
		return 0
	} else if y > 100 {
		return 2
	}
	return 1
}

func sumTo(n int) int {
	s := 0
	for i := 1; i <= n; i++ {
		if i == 3 {
			continue
		}
		if i > 50 {
			break
		}
		s += i
	}
	return s
}

func countDown(n int) (steps int) {
	for n > 0 {
		n -= 3
		steps++
	}
	return
}

func forever(limit int) int {
	i := 0
	for {
		i++
		if i >= limit {
			break
		}
	}
	return i
}

func shadow(x int) (int, int) {
	y := x
	{
		x := x + 100
		y += x
	}
	if x := 7; x > 0 {
		y += x
	}
	return x, y
}

func nested(n int) int {
	t := 0
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if j > i {
				break
			}
			if (i+j)*1 == 3 {
				continue
			}
			t += i*10 + j
		}
	}
	return t
}

func check(x int) bool {
	if x < 0 {
		panic("negative")
	}
	return x > 10
}

func noop(x int) {
	if x > 1 {
		return
	}
	check(x)
}

// `false && check(-1)` never calls check.
func short(x int) (bool, bool) {
	return x > 0 && check(x), x > 0 || check(x)
}

func run(x int) int {
	noop(x)
	return classify(x) + sumTo(x)
}

// A loop that does not end: the oracle times out, the interpreter runs out of fuel.
func spin(x int) int {
	for x == x {
		x++
	}
	return x
}

// lhl-case: classify [-5]
// lhl-case: classify [0]
// lhl-case: classify [7]
// lhl-case: classify [51]
// lhl-case: classify [4611686018427387904]
// lhl-case: sumTo [10]
// lhl-case: sumTo [100]
// lhl-case: sumTo [-1]
// lhl-case: countDown [10]
// lhl-case: countDown [0]
// lhl-case: forever [5]
// lhl-case: forever [-5]
// lhl-case: shadow [1]
// lhl-case: nested [5]
// lhl-case: check [11]
// lhl-case: check [-1]
// lhl-case: noop [-4]
// lhl-case: noop [4]
// lhl-case: short [5]
// lhl-case: short [-5]
// lhl-case: short [20]
// lhl-case: run [12]
// lhl-case: run [-3]
// lhl-case: spin [0]
