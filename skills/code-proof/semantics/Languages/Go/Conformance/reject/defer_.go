// expect-reject: defer
package main

func g() {}

func f() int {
	defer g()
	return 1
}
