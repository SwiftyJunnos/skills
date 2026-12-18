// Int arithmetic: trapping + - * / % and unary minus at both limits, wrapping &+
// &- &*, truncating division and remainder signs, comparisons, min/max, compound
// assignment, Int.max/Int.min, decimal literals at the limits.

func add(_ a: Int, _ b: Int) -> Int { return a + b }
func sub(_ a: Int, _ b: Int) -> Int { return a - b }
func mul(_ a: Int, _ b: Int) -> Int { return a * b }
func div(_ a: Int, _ b: Int) -> Int { return a / b }
func rem(_ a: Int, _ b: Int) -> Int { return a % b }
func neg(_ a: Int) -> Int { return -a }
func wadd(_ a: Int, _ b: Int) -> Int { return a &+ b }
func wsub(_ a: Int, _ b: Int) -> Int { return a &- b }
func wmul(_ a: Int, _ b: Int) -> Int { return a &* b }
func mm(_ a: Int, _ b: Int) -> (Int, Int) { return (min(a, b), max(a, b)) }
func limits() -> (Int, Int, Int) { return (Int.max, Int.min, Int.max &+ Int.min) }
func lits() -> (Int, Int, Int) {
    let a = 9223372036854775807
    let b = -9223372036854775808
    let c = -0
    return (a, b, c)
}

func cmp(_ a: Int, _ b: Int) -> Int {
    var r = 0
    if a < b { r += 1 }
    if a <= b { r += 10 }
    if a > b { r += 100 }
    if a >= b { r += 1000 }
    if a == b { r += 10000 }
    if a != b { r += 100000 }
    return r
}

func compound(_ a: Int, _ b: Int) -> Int {
    var x = a
    x += b
    x -= 3
    x *= 2
    x /= 3
    x %= 1000
    return x
}

func chain(_ a: Int) -> Int {
    // left to right: (a + 1) - 2, the overflow of the first step traps
    return a + 1 - 2
}

// lhl-case: add [9223372036854775807, 1]
// lhl-case: add [-9223372036854775808, -1]
// lhl-case: add [-9223372036854775808, 9223372036854775807]
// lhl-case: sub [-9223372036854775808, 1]
// lhl-case: sub [0, -9223372036854775808]
// lhl-case: sub [-1, -9223372036854775808]
// lhl-case: mul [4611686018427387904, 2]
// lhl-case: mul [-4611686018427387904, 2]
// lhl-case: mul [-9223372036854775808, -1]
// lhl-case: mul [3037000499, 3037000499]
// lhl-case: div [7, 2]
// lhl-case: div [-7, 2]
// lhl-case: div [7, -2]
// lhl-case: div [1, 0]
// lhl-case: div [-9223372036854775808, -1]
// lhl-case: div [-9223372036854775808, 1]
// lhl-case: rem [7, 2]
// lhl-case: rem [-7, 2]
// lhl-case: rem [7, -2]
// lhl-case: rem [-7, -2]
// lhl-case: rem [5, 0]
// lhl-case: rem [-9223372036854775808, -1]
// lhl-case: neg [-9223372036854775808]
// lhl-case: neg [9223372036854775807]
// lhl-case: neg [0]
// lhl-case: wadd [9223372036854775807, 1]
// lhl-case: wsub [-9223372036854775808, 1]
// lhl-case: wmul [9223372036854775807, 3]
// lhl-case: wmul [-9223372036854775808, -1]
// lhl-case: mm [3, -1]
// lhl-case: mm [-9223372036854775808, 9223372036854775807]
// lhl-case: mm [5, 5]
// lhl-case: limits []
// lhl-case: lits []
// lhl-case: cmp [1, 2]
// lhl-case: cmp [2, 2]
// lhl-case: cmp [3, 2]
// lhl-case: compound [10, 5]
// lhl-case: compound [9223372036854775807, 1]
// lhl-case: compound [-2000, 0]
// lhl-case: chain [9223372036854775807]
// lhl-case: chain [9223372036854775806]
