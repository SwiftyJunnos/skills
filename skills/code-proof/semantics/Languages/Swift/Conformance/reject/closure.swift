// expect-reject: closures and function values
func f(_ xs: [Int]) -> Int { return xs.map { $0 + 1 }.count }
