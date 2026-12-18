// expect-reject: lambdas
fun f(xs: List<Long>): Long {
    var s = 0L
    xs.forEach { s += it }
    return s
}
