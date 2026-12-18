// expect-reject: nonisolated_attr
func f(_ a: Int) -> Int {
    func g(_ b: Int) -> Int { return b }
    return g(a)
}
