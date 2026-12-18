// expect-reject: default, vararg or context parameters
fun g(a: Long, b: Long = 2L): Long = a - b
fun f(): Long = g(1L, 2L)
