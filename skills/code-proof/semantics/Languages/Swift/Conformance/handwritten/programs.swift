// Small whole programs over the slice: arrays doubled through +=, element updates
// that read the same var array, an optional var reset to nil, Boolean updates,
// re-slicing a slice by its own startIndex..<endIndex, a wrapping Fibonacci, a
// running maximum from Int.min, a reversal with a decreasing index.

func a(_ xs: [Int]) -> Int { var ys = xs; ys += ys; ys.append(contentsOf: ys); return ys.count }
func b(_ xs: [Int], _ i: Int) -> Int { var ys = xs; ys[i] = ys[i] + 1; return ys[i] }
func c(_ o: Int?) -> Int { var x = o; x = nil; return x ?? 3 }
func d(_ t: Bool) -> Bool { var u = t; u = !u && t || u; return u }
func e(_ xs: [Int]) -> ArraySlice<Int> { let s = xs[1..<xs.count]; return s[s.startIndex..<s.endIndex] }
func f(_ n: Int) -> (Int, Int) { var a = 0; var b = 1; for _ in 0..<n { let t = a &+ b; a = b; b = t }; return (a, b) }
func g(_ xs: [Int]) -> Int { var m = Int.min; for x in xs { m = max(m, x) }; return m }
func h(_ xs: [Int]) -> [Int] { var out: [Int] = []; var i = xs.count - 1; while i >= 0 { out.append(xs[i]); i -= 1 }; return out }
// lhl-case: a [[1, 2]]
// lhl-case: b [[1, 9223372036854775807], 1]
// lhl-case: b [[1, 2], 0]
// lhl-case: c [5]
// lhl-case: d [true]
// lhl-case: e [[1, 2, 3]]
// lhl-case: e [[]]
// lhl-case: f [10]
// lhl-case: f [100]
// lhl-case: g [[]]
// lhl-case: g [[3, -1, 7]]
// lhl-case: h [[1, 2, 3]]
