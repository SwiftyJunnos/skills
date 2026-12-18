// expect-reject: initializer
// Array<Int>() has no argument: the initializer is checked before its arity.
func f() -> [Int] { return Array<Int>() }
