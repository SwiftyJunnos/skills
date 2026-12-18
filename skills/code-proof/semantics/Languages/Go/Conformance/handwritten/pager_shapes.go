// A cursor-paging idiom: a window of a slice, a cursor returned with a flag,
// and an accumulator grown by append in a loop. Two cursor rules: `stop` (the
// next window starts where this one stopped) and `skip` (one past it).
package main

func window(xs []int, at, width int) (win []int, after int, more bool) {
	stop := min(at+width, len(xs))
	win = xs[at:stop]
	if stop < len(xs) {
		return win, stop, true
	}
	return win, 0, false
}

func windowSkip(xs []int, at, width int) (win []int, after int, more bool) {
	stop := min(at+width, len(xs))
	win = xs[at:stop]
	if stop < len(xs) {
		return win, stop + 1, true
	}
	return win, 0, false
}

func gather(xs []int, width int) []int {
	if width < 1 {
		panic("width must be >= 1")
	}
	var acc []int
	at, more := 0, true
	for more {
		var win []int
		win, at, more = window(xs, at, width)
		acc = append(acc, win...)
	}
	return acc
}

func gatherSkip(xs []int, width int) []int {
	if width < 1 {
		panic("width must be >= 1")
	}
	var acc []int
	at, more := 0, true
	for more {
		var win []int
		win, at, more = windowSkip(xs, at, width)
		acc = append(acc, win...)
	}
	return acc
}

// How many windows `gather` reads.
func rounds(xs []int, width int) int {
	n, at, more := 0, 0, true
	for more {
		_, at, more = window(xs, at, width)
		n++
	}
	return n
}

// lhl-case: gather [[], 1]
// lhl-case: gather [[0, 1], 1]
// lhl-case: gather [[1, 2, 3, 4, 5], 1]
// lhl-case: gather [[1, 2, 3, 4, 5], 2]
// lhl-case: gather [[1, 2, 3, 4, 5], 5]
// lhl-case: gather [[1, 2, 3, 4, 5], 9]
// lhl-case: gather [[1, 2], 0]
// lhl-case: gather [[1, 2], -1]
// lhl-case: gather [[1, 2], -9223372036854775808]
// lhl-case: gather [[1, 2, 3], 9223372036854775807]
// lhl-case: gatherSkip [[], 1]
// lhl-case: gatherSkip [[0, 1], 1]
// lhl-case: gatherSkip [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: gatherSkip [[0, 1, 2, 3, 4, 5], 2]
// lhl-case: gatherSkip [[1, 2, 3], 3]
// lhl-case: gatherSkip [[1, 2], 0]
// lhl-case: gatherSkip [[1, 2], -1]
// lhl-case: gatherSkip [[1, 2, 3], 9223372036854775807]
// lhl-case: window [[1, 2, 3], 1, 1]
// lhl-case: window [[1, 2, 3], 3, 1]
// lhl-case: window [[1, 2, 3], 5, 1]
// lhl-case: window [[1, 2, 3], -1, 2]
// lhl-case: window [[1, 2, 3], 0, -2]
// lhl-case: window [[1, 2, 3], 0, 0]
// lhl-case: window [[1, 2, 3], 2, 9223372036854775807]
// lhl-case: window [[1, 2, 3], 9223372036854775807, 1]
// lhl-case: window [[1, 2, 3], 1, -9223372036854775808]
// lhl-case: windowSkip [[1, 2, 3], 0, 2]
// lhl-case: windowSkip [[1, 2, 3], 4, 1]
// lhl-case: windowSkip [[1, 2, 3], 1, 9223372036854775807]
// lhl-case: rounds [[1, 2, 3, 4, 5], 2]
// lhl-case: rounds [[], 3]
// lhl-case: rounds [[1, 2, 3], 9223372036854775807]
