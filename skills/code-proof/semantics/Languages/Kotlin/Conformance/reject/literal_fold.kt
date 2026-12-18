// expect-reject: compile-time folding
fun f(a: Long): Long {
    val x: Long = 2147483647 + 1
    return a + x
}
