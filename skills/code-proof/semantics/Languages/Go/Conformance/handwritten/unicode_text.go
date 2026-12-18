// Non-ASCII text outside identifiers stays in the slice: comments (é, 𐐀) and
// the panic message, which the harness reports byte for byte. Identifiers are
// ASCII-only (reject/unicode_*.go).
package main

func f(x int) int {
	if x > 0 {
		panic("é𐐀 δ")
	}
	return 1 // ünïcode
}

// lhl-case: f [1]
// lhl-case: f [0]
