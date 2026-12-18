// expect-reject: named arguments out of parameter order
fun g(a: Long, b: Long): Long = a - b
fun f(): Long = g(b = 1L, a = 2L)
