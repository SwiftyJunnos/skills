// expect-reject: a MutableList local must be a val with an initializer
fun f(): Int {
    var m = mutableListOf(1L)
    m.add(2L)
    return m.size
}
