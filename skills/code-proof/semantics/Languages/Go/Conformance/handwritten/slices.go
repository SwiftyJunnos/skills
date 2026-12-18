// []int: len, indexing with the bounds panic, two-index slicing (bounds up to
// the capacity, sharing the backing array: reslicing beyond the length exposes
// the original elements), composite literals, nil, and append on an owned
// accumulator (by element and spread).
package main

func at(xs []int, i int) int { return xs[i] }

func part(xs []int, lo, hi int) []int { return xs[lo:hi] }

func from(xs []int, lo int) []int { return xs[lo:] }

func upto(xs []int, hi int) []int { return xs[:hi] }

func whole(xs []int) []int { return xs[:] }

// xs[a:b][c:d]: the second slice's bounds are checked against cap(xs[a:b]) = cap(xs) - a.
func twice(xs []int, a, b, c, d int) []int { return xs[a:b][c:d] }

// A window of a window, then indexed past its length (a panic) or within it.
func peek(xs []int, a, b, i int) int {
	w := xs[a:b]
	return w[i]
}

func lit(n int) (int, []int) {
	s := []int{n, n + 1, n * 2}
	return len(s), s[1:]
}

func empty() (int, []int, []int) {
	var s []int
	t := []int{}
	return len(s), s, t[0:0]
}

func build(n int) []int {
	var out []int
	for i := 0; i < n; i++ {
		out = append(out, i*i)
	}
	return out
}

func concat(a, b []int) []int {
	out := []int{}
	out = append(out, a...)
	out = append(out, -1, -2)
	out = append(out, b...)
	return out
}

func total(xs []int) (s int) {
	for i := 0; i < len(xs); i++ {
		s += xs[i]
	}
	return
}

func reverse(xs []int) []int {
	var out []int
	for i := len(xs) - 1; i >= 0; i-- {
		out = append(out, xs[i])
	}
	return out
}

// Windows of xs of width w, every window's sum appended.
func sums(xs []int, w int) []int {
	var out []int
	for i := 0; i+w <= len(xs); i++ {
		out = append(out, total(xs[i:i+w]))
	}
	return out
}

func lenOfBuilt(n int) int {
	return len(build(n))
}

// lhl-case: at [[10, 20, 30], 0]
// lhl-case: at [[10, 20, 30], 2]
// lhl-case: at [[10, 20, 30], 3]
// lhl-case: at [[10, 20, 30], -1]
// lhl-case: at [[], 0]
// lhl-case: at [[1], 9223372036854775807]
// lhl-case: part [[1, 2, 3, 4], 1, 3]
// lhl-case: part [[1, 2, 3, 4], 3, 1]
// lhl-case: part [[1, 2, 3, 4], 0, 5]
// lhl-case: part [[1, 2, 3, 4], -1, 2]
// lhl-case: part [[1, 2, 3, 4], 4, 4]
// lhl-case: part [[1, 2, 3, 4], 5, 5]
// lhl-case: part [[], 0, 0]
// lhl-case: from [[1, 2, 3], 1]
// lhl-case: from [[1, 2, 3], 3]
// lhl-case: from [[1, 2, 3], 4]
// lhl-case: upto [[1, 2, 3], 2]
// lhl-case: upto [[1, 2, 3], 4]
// lhl-case: whole [[5, 6]]
// lhl-case: twice [[1, 2, 3, 4, 5], 1, 2, 0, 4]
// lhl-case: twice [[1, 2, 3, 4, 5], 1, 2, 0, 5]
// lhl-case: twice [[1, 2, 3, 4, 5], 1, 3, 2, 3]
// lhl-case: twice [[1, 2, 3, 4, 5], 0, 0, 0, 5]
// lhl-case: twice [[1, 2, 3, 4, 5], 2, 4, 3, 1]
// lhl-case: twice [[1, 2, 3, 4, 5], 6, 7, 0, 0]
// lhl-case: peek [[1, 2, 3, 4], 1, 2, 0]
// lhl-case: peek [[1, 2, 3, 4], 1, 2, 1]
// lhl-case: lit [7]
// lhl-case: empty []
// lhl-case: build [0]
// lhl-case: build [5]
// lhl-case: build [100]
// lhl-case: concat [[1, 2], [3]]
// lhl-case: concat [[], []]
// lhl-case: total [[1, 2, 3, 9223372036854775807]]
// lhl-case: reverse [[1, 2, 3]]
// lhl-case: reverse [[]]
// lhl-case: sums [[1, 2, 3, 4, 5], 2]
// lhl-case: sums [[1, 2, 3], 4]
// lhl-case: sums [[1, 2, 3], 0]
// lhl-case: lenOfBuilt [37]
