// expect-reject: where clauses
func f(_ a: [Int]) -> Int {
    var s = 0
    for x in a where x > 0 { s += x }
    return s
}
