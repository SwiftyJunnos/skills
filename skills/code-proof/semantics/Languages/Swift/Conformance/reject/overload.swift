// expect-reject: overloaded function
func f(_ a: Int) -> Int { return a }
func f(_ a: Bool) -> Int { return 1 }
