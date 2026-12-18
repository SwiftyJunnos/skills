// expect-reject: exception constructor arguments other than one string literal
fun f(a: Long): Long {
    if (a < 0L) throw IllegalStateException("neg", null)
    return a
}
