// expect-reject: recursion
func down(_ n: Int) -> Int {
    if n <= 0 { return 0 }
    return down(n - 1)
}
