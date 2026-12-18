// expect-reject: a MutableList used as a value
fun g(ys: List<Long>): Int = ys.size
fun f(): Int {
    val m = mutableListOf(1L)
    return g(m)
}
