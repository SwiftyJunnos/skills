// expect-reject: java/util/ArrayList
fun f(): Int {
    val m = ArrayList<Long>()
    m.add(1L)
    return m.size
}
