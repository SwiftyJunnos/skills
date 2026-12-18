// expect-reject: initializer
// Two labeled arguments: the initializer is checked before its arity.
func f() -> [Int] { return Array(repeating: 2, count: 3) }
