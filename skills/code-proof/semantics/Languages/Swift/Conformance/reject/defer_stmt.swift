// expect-reject: errors: throw, try, do/catch, defer
func f(_ a: Int) -> Int {
    defer { _ = a }
    return a
}
