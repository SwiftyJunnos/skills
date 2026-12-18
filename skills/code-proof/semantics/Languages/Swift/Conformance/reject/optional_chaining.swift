// expect-reject: closures
func f(_ a: [Int], _ o: Int?) -> Int? { return o.map { $0 + a.count } ?? nil }
