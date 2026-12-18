// expect-reject: function kotlin/collections/MutableList.removeAt
fun f(): Int {
    val m = mutableListOf(1L, 2L)
    m.removeAt(0)
    return m.size
}
