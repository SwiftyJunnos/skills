// expect-reject: when with a subject
fun f(a: Long): Long = when (a) { 0L -> 1L; else -> 2L }
