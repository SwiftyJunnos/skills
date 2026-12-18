// Arrays and slices: value semantics (copies are independent), count/isEmpty,
// indexing with its trap, slices that keep the base's indices (startIndex,
// endIndex, s[i] with base indices, a slice of a slice), Array(slice), +, +=,
// append, append(contentsOf:), element assignment and compound assignment, ==.

func get(_ xs: [Int], _ i: Int) -> Int { return xs[i] }
func slice(_ xs: [Int], _ a: Int, _ b: Int) -> [Int] { return Array(xs[a..<b]) }
func sliceRaw(_ xs: [Int], _ a: Int, _ b: Int) -> ArraySlice<Int> { return xs[a..<b] }
func sliceBounds(_ xs: [Int], _ a: Int, _ b: Int) -> (Int, Int, Int, Bool) {
    let s = xs[a..<b]
    return (s.startIndex, s.endIndex, s.count, s.isEmpty)
}
func sliceGet(_ xs: [Int], _ a: Int, _ b: Int, _ i: Int) -> Int {
    let s = xs[a..<b]
    return s[i]
}
func subSlice(_ xs: [Int], _ a: Int, _ b: Int, _ c: Int, _ d: Int) -> (ArraySlice<Int>, Int) {
    let s = xs[a..<b]
    let t = s[c..<d]
    return (t, t.startIndex)
}

func copies(_ xs: [Int]) -> ([Int], [Int]) {
    var ys = xs
    ys.append(9)
    let zs = ys
    ys[0] = -1
    return (zs, ys)
}

func edits(_ xs: [Int], _ i: Int) -> [Int] {
    var ys = xs
    ys[i] += 10
    ys += [7, 8]
    ys.append(contentsOf: xs[0..<1])
    ys.append(contentsOf: [5])
    return ys
}

func build(_ n: Int) -> [Int] {
    var acc: [Int] = []
    var i = 0
    while i < n {
        acc.append(i)
        i += 1
    }
    return acc + acc
}

func eqs(_ xs: [Int], _ ys: [Int]) -> (Bool, Bool, Bool) {
    return (xs == ys, xs != ys, xs == [])
}

func sizes(_ xs: [Int]) -> (Int, Bool, Int, Int) {
    return (xs.count, xs.isEmpty, xs.startIndex, xs.endIndex)
}

// lhl-case: get [[1, 2, 3], 2]
// lhl-case: get [[1, 2, 3], 3]
// lhl-case: get [[1, 2, 3], -1]
// lhl-case: get [[], 0]
// lhl-case: slice [[1, 2, 3, 4], 1, 3]
// lhl-case: slice [[1, 2, 3, 4], 3, 1]
// lhl-case: slice [[1, 2, 3, 4], 0, 5]
// lhl-case: slice [[1, 2, 3, 4], -1, 2]
// lhl-case: slice [[1, 2, 3, 4], 4, 4]
// lhl-case: slice [[], 0, 0]
// lhl-case: sliceRaw [[1, 2, 3, 4], 1, 3]
// lhl-case: sliceBounds [[1, 2, 3, 4], 1, 3]
// lhl-case: sliceBounds [[1, 2, 3, 4], 2, 2]
// lhl-case: sliceGet [[1, 2, 3, 4], 1, 3, 1]
// lhl-case: sliceGet [[1, 2, 3, 4], 1, 3, 2]
// lhl-case: sliceGet [[1, 2, 3, 4], 1, 3, 0]
// lhl-case: sliceGet [[1, 2, 3, 4], 1, 3, 3]
// lhl-case: subSlice [[1, 2, 3, 4, 5], 1, 4, 2, 4]
// lhl-case: subSlice [[1, 2, 3, 4, 5], 1, 4, 0, 2]
// lhl-case: subSlice [[1, 2, 3, 4, 5], 1, 4, 2, 5]
// lhl-case: subSlice [[1, 2, 3, 4, 5], 1, 4, 3, 2]
// lhl-case: copies [[4, 5]]
// lhl-case: copies [[]]
// lhl-case: edits [[1, 2], 1]
// lhl-case: edits [[1, 2], 2]
// lhl-case: edits [[9223372036854775800, 2], 0]
// lhl-case: edits [[], 0]
// lhl-case: build [3]
// lhl-case: build [0]
// lhl-case: eqs [[1, 2], [1, 2]]
// lhl-case: eqs [[1], [2]]
// lhl-case: eqs [[], []]
// lhl-case: sizes [[]]
// lhl-case: sizes [[3, 4]]
