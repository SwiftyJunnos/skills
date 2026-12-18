// expect-reject: non-ASCII identifier
package main

func 𐐀() int { return 16 }

func f() int { return 𐐀() }
