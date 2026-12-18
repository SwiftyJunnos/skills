// expect-reject: desugared local
fun f(): Long {
    val m = mutableListOf(1L)
    m[0]++
    return m[0]
}
