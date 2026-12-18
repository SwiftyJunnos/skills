// The scopes of optional bindings in guard, if and while (found by testing,
// DIVERGENCES.md 1): a guard's bindings are visible to its later conditions
// and after it, never in its else body, which sees the enclosing names; an if's or
// while's bindings are visible in the then branch or body only.

func f_g0(_ x: Int?) -> Int { guard let x = x else { return x ?? 7 }; return x }
func f_g1(_ x: Int?) -> Int { guard let x = x, x > 4 else { return x ?? 7 }; return x }
func f_g2(_ x: Int?, _ y: Int?) -> Int { guard let x = x, let y = y, x < y else { return (x ?? 10) + (y ?? 20) }; return x + y }
func f_g3(_ n: Int?) -> Int { guard var n = n else { return n ?? 33 }; n += 1; return n }
func f_g4(_ x: Int, _ o: Int?) -> Int {
    guard let x = o, x > 4 else { return x }
    return x
}
func f_g5() -> Int {
    let x = 99
    guard let x = Optional(2), x > 4 else { return x }
    return x
}
func f_g6(_ o: Int?) -> Int { let x = 99; guard false, let x = o else { return x }; return x }
func id_g7(_ x: Int) -> Int { return x }
func f_g7(_ o: Int?) -> Int { let x = 99; guard let x = o, x > 4 else { return id_g7(x) }; return x }
func f_g8(_ o: Int?) -> Int {
    let x = -1
    guard let x = o, x > 4 else { precondition(x < 0); return x }
    return x
}
func f_g9(_ o: Int?) -> Bool {
    let x = 99
    guard let x = o, x > 4 else { return x == 99 }
    return x == 99
}
func f_g10(_ o: Int?) -> Int { let x = 99; guard let x = o, x > 4 else { let x = x + 1; return x }; return x }
func f_g11(_ a: Int?, _ b: Int?) -> Int { let x = 11, y = 22; guard let x = a, let y = b, x > y else { return x + y }; return x - y }
func a(_ o: Int?) -> Int { let x = 99; if let x = o, x > 4 { return x } else { return x } }
func b(_ o: Int?) -> Int { let x = 99; if let x = o, x > 4 { return x } else if let y = o { return y + x } else { return x + 1 } }
func c(_ o: Int?) -> Int { let x = 99; var n = 0; while let x = o, x > n { n += 1; if n > 3 { break } }; return x + n }
func d(_ o: Int?) -> Int { var x = 1; if let x = o { _ = x }; x += 1; return x }

// lhl-case: f_g0 [null]
// lhl-case: f_g0 [3]
// lhl-case: f_g1 [2]
// lhl-case: f_g1 [null]
// lhl-case: f_g1 [5]
// lhl-case: f_g2 [null,3]
// lhl-case: f_g2 [2,null]
// lhl-case: f_g2 [5,2]
// lhl-case: f_g2 [1,2]
// lhl-case: f_g3 [null]
// lhl-case: f_g3 [4]
// lhl-case: f_g4 [99,2]
// lhl-case: f_g4 [99,null]
// lhl-case: f_g4 [99,5]
// lhl-case: f_g5 []
// lhl-case: f_g6 [2]
// lhl-case: f_g7 [2]
// lhl-case: f_g8 [2]
// lhl-case: f_g9 [2]
// lhl-case: f_g10 [2]
// lhl-case: f_g11 [2,3]
// lhl-case: a [2]
// lhl-case: a [5]
// lhl-case: a [null]
// lhl-case: b [2]
// lhl-case: b [5]
// lhl-case: b [null]
// lhl-case: c [2]
// lhl-case: c [null]
// lhl-case: d [7]
