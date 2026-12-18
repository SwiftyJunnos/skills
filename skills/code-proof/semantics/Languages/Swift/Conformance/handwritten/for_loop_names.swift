// Loop variables whose names contain `try`, `case` or `await`, a backticked
// keyword as the name, and comments before `in`: ordinary for-in loops; only the
// keywords themselves (`for try`, `for await`, `for case`) start other loops.
func entries(_ xs: [Int]) -> Int {
    var s = 0
    for entry in xs { s += entry }
    for retry in xs { s += retry * 10 }
    return s
}
func shows(_ xs: [Int]) -> Int {
    var s = 0
    for showcase in xs { s += showcase }
    for awaiting in xs { s -= awaiting }
    for `try` in xs { s += `try` * 100 }
    return s
}
func comments(_ xs: [Int]) -> Int {
    var s = 0
    for x /* try */ in xs { s += x }
    for /* case */ y in xs { s += y * 2 }
    return s
}
// lhl-case: entries [[1, 2, 3]]
// lhl-case: entries [[]]
// lhl-case: shows [[4, -5]]
// lhl-case: comments [[1, 2]]
