// expect-reject: recursion
fun ping(n: Long): Long = if (n <= 0L) 0L else pong(n - 1L)
fun pong(n: Long): Long = ping(n)
