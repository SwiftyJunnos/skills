// expect-reject: apiName
// An unnamed parameter with an argument label is still a labeled parameter.
func f(a _: Int) -> Int { return 1 }
