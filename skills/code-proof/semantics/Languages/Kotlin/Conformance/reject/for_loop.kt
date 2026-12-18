// expect-reject: for loops (iterators)
fun f(xs: List<Long>): Long {
    var s = 0L
    for (x in xs) s += x
    return s
}
