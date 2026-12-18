// expect-reject: labels
fun f(n: Long): Long {
    var i = 0L
    outer@ while (i < n) {
        while (true) { break@outer }
    }
    return i
}
