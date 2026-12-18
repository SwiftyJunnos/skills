// expect-reject: function name longer than 32 characters
// A 33-character function name: beyond maxNameLen (the lookup theorems
// compare names in the kernel).
package main

func aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa(x int) int { return x }
