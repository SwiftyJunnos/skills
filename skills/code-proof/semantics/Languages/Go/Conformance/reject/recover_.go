// expect-reject: recover
package main

func f() bool { return recover() == nil }
