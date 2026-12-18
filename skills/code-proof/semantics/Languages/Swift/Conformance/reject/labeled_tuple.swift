// expect-reject: type (a: Swift.Int, b: Swift.Int)
func f(_ a: Int) -> (a: Int, b: Int) { return (a: a, b: a) }
