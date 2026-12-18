// expect-reject: function kotlin/collections/MutableList.subList
fun f(): List<Long> {
    val m = mutableListOf(1L, 2L, 3L)
    val v: List<Long> = m.subList(0, 2)
    m.add(4L)
    return v
}
