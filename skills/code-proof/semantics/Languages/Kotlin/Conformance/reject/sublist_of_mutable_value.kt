// expect-reject: a MutableList initialised other than by mutableListOf or toMutableList
fun f(): List<Long> {
    val m = mutableListOf(1L, 2L, 3L)
    val v = m.subList(0, 2)
    m.add(4L)
    return v
}
