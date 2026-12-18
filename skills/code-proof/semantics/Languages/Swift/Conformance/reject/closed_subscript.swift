// expect-reject: outside the slice
func f(_ a: [Int]) -> Int { return a[0...1].count }
