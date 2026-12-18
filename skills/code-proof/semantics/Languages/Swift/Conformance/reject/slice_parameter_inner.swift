// expect-reject: ArraySlice<Int> parameters
// Also for a function only called with a slice, never an entry.
func g(_ xs: ArraySlice<Int>) -> Int { return xs.startIndex }
func f(_ xs: [Int]) -> Int { return g(xs[1..<xs.count]) }
