// expect-reject: throw of something other than
fun f(a: Long): Long {
    if (a < 0L) throw Exception("neg")
    return a
}
