// expect-reject: strings, characters and other literals
func f(_ a: Int) -> Int {
    precondition(a > 0, "a = \(a)")
    return a
}
