// expect-reject: local functions
fun f(a: Long): Long {
    fun g(b: Long): Long = b + 1L
    return g(a)
}
