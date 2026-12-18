// Int?: nil and Optional(v) arguments and results, == and != between optionals and
// with nil, ! (a trap on nil), ??, chains of ??, if let / while let / guard let with
// further Boolean conditions, var bindings, Optional(e), optionals in tuples.

func orZero(_ x: Int?) -> Int { return x ?? 0 }
func force(_ x: Int?) -> Int { return x! }
func isNil(_ x: Int?) -> Bool { return x == nil }
func notNil(_ x: Int?) -> Bool { return x != nil }
func eq(_ x: Int?, _ y: Int?) -> (Bool, Bool) { return (x == y, x != y) }
func pick(_ b: Bool, _ x: Int) -> Int? { return b ? x : nil }
func wrap(_ x: Int) -> Int? { return Optional(x + 1) }
func chain(_ x: Int?, _ y: Int?) -> Int { return x ?? y ?? -1 }

func bigOnly(_ x: Int?) -> Int {
    if let v = x, v > 10 { return v }
    return 0
}

func varBinding(_ x: Int?) -> Int {
    if var v = x {
        v += 1
        return v
    }
    return -1
}

func countUp(_ start: Int?, _ limit: Int) -> Int {
    var c: Int? = start
    var n = 0
    while let v = c, v < limit {
        n += 1
        c = v + 1
    }
    return n
}

func firstOrNil(_ xs: [Int]) -> Int? {
    if xs.isEmpty { return nil }
    return xs[0]
}

func pairs(_ x: Int?) -> (Int?, Int, (Int?, Bool)) {
    return (x, x ?? 5, (nil, x == 3))
}

// lhl-case: orZero [null]
// lhl-case: orZero [-4]
// lhl-case: force [null]
// lhl-case: force [9223372036854775807]
// lhl-case: isNil [null]
// lhl-case: isNil [0]
// lhl-case: notNil [null]
// lhl-case: notNil [0]
// lhl-case: eq [null, null]
// lhl-case: eq [null, 1]
// lhl-case: eq [1, 1]
// lhl-case: eq [1, 2]
// lhl-case: pick [true, 3]
// lhl-case: pick [false, 3]
// lhl-case: wrap [9223372036854775807]
// lhl-case: wrap [1]
// lhl-case: chain [null, null]
// lhl-case: chain [null, 4]
// lhl-case: chain [3, 4]
// lhl-case: bigOnly [null]
// lhl-case: bigOnly [11]
// lhl-case: bigOnly [10]
// lhl-case: varBinding [null]
// lhl-case: varBinding [9223372036854775807]
// lhl-case: countUp [0, 5]
// lhl-case: countUp [null, 5]
// lhl-case: countUp [9, 5]
// lhl-case: firstOrNil [[]]
// lhl-case: firstOrNil [[42, 43]]
// lhl-case: pairs [null]
// lhl-case: pairs [3]
