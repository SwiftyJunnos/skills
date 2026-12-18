// expect-reject: recursion
fun down(n: Long): Long {
    if (n <= 0L) return 0L
    return down(n - 1L)
}
