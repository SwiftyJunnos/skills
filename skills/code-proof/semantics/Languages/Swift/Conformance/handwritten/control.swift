// Control flow and evaluation order: if/else if/else, guard, while, repeat-while
// (continue goes to the condition), for over half-open and closed ranges (an empty
// range is fine; lo > hi traps) and over arrays and slices, break, continue, early
// return, short-circuit && and || (the right side only if needed), ?: and ??,
// left-to-right operands before the operation's check, precondition and
// fatalError, Unit functions, shadowing in nested scopes, discards.

func boom(_ n: Int) -> Int {
    precondition(n >= 0)
    return n
}

func firstThrows(_ a: Int, _ b: Int) -> Int { return boom(a) + boom(b) }
func shortAnd(_ a: Int) -> Bool { return a > 0 && boom(a - 5) > 0 }
func shortOr(_ a: Int) -> Bool { return a > 0 || boom(a) > 0 }
func ternary(_ a: Int) -> Int { return a > 0 ? a : boom(a) }
func coalesce(_ o: Int?, _ a: Int) -> Int { return o ?? boom(a) }

func classify(_ n: Int) -> Int {
    if n < 0 { return -1 } else if n == 0 { return 0 } else if n < 10 { return 1 } else { return 2 }
}

func guarded(_ o: Int?, _ n: Int) -> Int {
    guard let v = o else { return -1 }
    guard n != v else { return 0 }
    return v + n
}

func loopSum(_ n: Int) -> Int {
    var s = 0
    var i = 0
    while i < n {
        i += 1
        if i == 3 { continue }
        if i > 7 { break }
        s += i
    }
    return s
}

func repeatSum(_ n: Int) -> Int {
    var s = 0
    var i = 0
    repeat {
        i += 1
        if i == 2 { continue }
        s += i
    } while i < n
    return s
}

func ranges(_ a: Int, _ b: Int) -> (Int, Int) {
    var open = 0
    for i in a..<b { open += i }
    var closed = 0
    for i in a...b { closed += i }
    return (open, closed)
}

func overSeq(_ xs: [Int]) -> Int {
    var s = 0
    for x in xs { s = s * 10 + x }
    for x in xs[1..<xs.count] { s += x }
    for _ in xs { s += 1000 }
    return s
}

func nested(_ n: Int) -> Int {
    var total = 0
    for i in 0..<n {
        var j = 0
        while true {
            if j >= i { break }
            total += j
            j += 1
        }
    }
    return total
}

func early(_ xs: [Int]) -> Int {
    var i = 0
    while i < xs.count {
        if xs[i] < 0 { return i }
        i += 1
    }
    return -1
}

func unitWork(_ n: Int) {
    if n < 0 { return }
    precondition(n != 3, "three")
}

func callsUnit(_ n: Int) -> Int {
    unitWork(n)
    unitWork(n + 1)
    _ = boom(n)
    return n
}

func shadow(_ n: Int) -> Int {
    let x = n
    var r = 0
    if n > 0 {
        let x = n + 100
        r += x
    }
    for x in 0..<2 { r += x }
    return r + x
}

func failing(_ n: Int) -> Int {
    if n == 7 { fatalError() }
    if n == 8 { fatalError("eight") }
    return n
}

func swap(_ p: (Int, Int)) -> (Int, Int) {
    let (a, b) = p
    return (b, a)
}

func useSwap(_ a: Int) -> (Int, Int) { return swap((a, a + 1)) }

// lhl-case: firstThrows [-1, -2]
// lhl-case: firstThrows [1, -2]
// lhl-case: firstThrows [1, 2]
// lhl-case: shortAnd [0]
// lhl-case: shortAnd [3]
// lhl-case: shortAnd [9]
// lhl-case: shortOr [1]
// lhl-case: shortOr [-1]
// lhl-case: ternary [5]
// lhl-case: ternary [-5]
// lhl-case: coalesce [3, -1]
// lhl-case: coalesce [null, -1]
// lhl-case: coalesce [null, 4]
// lhl-case: classify [-5]
// lhl-case: classify [0]
// lhl-case: classify [9]
// lhl-case: classify [10]
// lhl-case: guarded [null, 1]
// lhl-case: guarded [2, 2]
// lhl-case: guarded [2, 3]
// lhl-case: loopSum [10]
// lhl-case: loopSum [0]
// lhl-case: repeatSum [0]
// lhl-case: repeatSum [5]
// lhl-case: ranges [1, 4]
// lhl-case: ranges [3, 3]
// lhl-case: ranges [4, 3]
// lhl-case: ranges [9223372036854775806, 9223372036854775807]
// lhl-case: overSeq [[1, 2, 3]]
// lhl-case: overSeq [[]]
// lhl-case: nested [5]
// lhl-case: early [[1, 2, -3, -4]]
// lhl-case: early [[]]
// lhl-case: unitWork [-1]
// lhl-case: unitWork [3]
// lhl-case: unitWork [4]
// lhl-case: callsUnit [2]
// lhl-case: callsUnit [3]
// lhl-case: shadow [5]
// lhl-case: shadow [-5]
// lhl-case: failing [7]
// lhl-case: failing [8]
// lhl-case: failing [9]
// lhl-case: useSwap [9223372036854775807]
// lhl-case: useSwap [1]
