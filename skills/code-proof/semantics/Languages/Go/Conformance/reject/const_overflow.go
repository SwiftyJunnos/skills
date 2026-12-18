// expect-reject: overflows
package main

func f() int { return 0x7fffffffffffffff + 0b1 }
