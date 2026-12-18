// expect-reject: lambdas
fun f(a: Long): Long {
    require(a >= 0L) { "negative" }
    return a
}
