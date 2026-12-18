// Unnamed parameters (`_: T`): each takes its argument's slot and nobody reads
// it, so the named parameters after it read their own arguments.

func f(_ x: Int, _: Int) -> Int { return x }
func g(_: Int, _ y: Int) -> Int { return y }
func h(_: Bool, _ a: [Int], _: Int?, _ n: Int) -> Int { return a.count + n }
func k(_: Int, _: Int) -> Int { return 7 }
func m(_ n: Int) -> Int { return g(n * 2, n + 1) + h(true, [n], nil, n) + k(n, f(n, 0)) }
// lhl-case: f [3, 4]
// lhl-case: g [3, 4]
// lhl-case: g [9223372036854775807, -9223372036854775808]
// lhl-case: h [false, [1, 2, 3], null, 5]
// lhl-case: h [true, [], 4, -1]
// lhl-case: k [1, 2]
// lhl-case: m [5]
