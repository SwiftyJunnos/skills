// expect-reject: outside the slice
func f(_ n: Int) -> Int {
    var s = 0
    for i in stride(from: 0, to: n, by: 2) { s += i }
    return s
}
