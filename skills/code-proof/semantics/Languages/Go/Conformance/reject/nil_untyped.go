// expect-reject: go vet
package main

func f() int {
	x := nil
	return len(x)
}
