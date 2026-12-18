// expect-reject: return of a multi-valued call
package main

func g() (int, int) { return 1, 2 }

func f() (int, int) { return g() }
