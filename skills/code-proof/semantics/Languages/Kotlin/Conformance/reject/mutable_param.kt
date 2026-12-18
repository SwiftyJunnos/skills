// expect-reject: parameter type MutableList<Long>
fun f(m: MutableList<Long>): Int {
    m.add(1L)
    return m.size
}
