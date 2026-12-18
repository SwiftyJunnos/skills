// expect-reject: a MutableList used as a value
fun f(xs: List<Long>): List<Long> {
    val m = xs.toMutableList()
    val view: List<Long> = m
    m.add(1L)
    return view
}
