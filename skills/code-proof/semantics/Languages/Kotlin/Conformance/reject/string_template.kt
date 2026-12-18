// expect-reject: strings
fun f(a: Long): Long {
    val s = "a=$a"
    return a
}
