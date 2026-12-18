// Multiple results: tuple assignment (both phases: all right-hand sides, then
// the targets left to right), named results with bare return, the blank
// identifier, var declarations with and without values.
package main

func divmod7(x int) (q, r int) {
	for x >= 7 {
		x -= 7
		q++
	}
	r = x
	return
}

func swap(a, b int) (int, int) {
	a, b = b, a
	return a, b
}

func rotate(a, b, c int) (int, int, int) {
	a, b, c = b, c, a
	return a, b, c
}

func same(a int) int {
	a, a = a+1, a+2
	return a
}

func pick(a, b int) int {
	_, y := swap(a, b)
	var p, q = divmod7(y)
	var z int
	var ok bool
	z, ok = p*100+q, y > 0
	if ok {
		return z
	}
	return -z
}

func fib(n int) (a int, b int) {
	a, b = 0, 1
	for i := 0; i < n; i++ {
		a, b = b, a+b
	}
	return
}

func zeros() (x int, ok bool, s []int) { return }

func chain(n int) int {
	q, r := divmod7(n)
	q2, r2 := divmod7(q)
	return q2*1000 + r2*100 + r
}

// lhl-case: divmod7 [50]
// lhl-case: divmod7 [6]
// lhl-case: divmod7 [-3]
// lhl-case: swap [1, 2]
// lhl-case: rotate [1, 2, 3]
// lhl-case: same [10]
// lhl-case: pick [3, 50]
// lhl-case: pick [3, -4]
// lhl-case: fib [10]
// lhl-case: fib [92]
// lhl-case: fib [93]
// lhl-case: fib [0]
// lhl-case: zeros []
// lhl-case: chain [400]
