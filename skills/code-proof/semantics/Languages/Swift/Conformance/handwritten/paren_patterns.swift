// Parentheses around a pattern: `for (x) in`, `let (x) =`, `var (y) =`, and a
// parenthesised element inside a tuple pattern.
func loopParen(_ xs: [Int]) -> Int {
    var s = 0
    for (x) in xs { s += x }
    for ((y)) in xs { s += y * 10 }
    return s
}
func letParen(_ a: Int) -> Int {
    let (x) = a + 1
    var (y) = x * 2
    y += 1
    let (p, (q)) = (x, y)
    return p * 1000 + q
}
// lhl-case: loopParen [[1, 2, 3]]
// lhl-case: letParen [4]
// lhl-case: letParen [-3]
