// expect-reject: safe calls
fun f(xs: List<Long>?): Int = xs?.size ?: 0
