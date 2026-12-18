// expect-reject: a MutableList mutation inside an expression
fun f(): Boolean {
    val m = mutableListOf(1L)
    return m.add(2L)
}
