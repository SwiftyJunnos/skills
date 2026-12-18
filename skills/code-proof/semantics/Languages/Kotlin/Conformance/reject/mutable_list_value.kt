// expect-reject: mutableListOf other than as the initializer of a local val
fun f(): List<Long> = mutableListOf(1L) + 2L
