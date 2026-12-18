// expect-reject: swiftc
func f(_ a: Int) -> Int {
    a = 2
    return a
}
