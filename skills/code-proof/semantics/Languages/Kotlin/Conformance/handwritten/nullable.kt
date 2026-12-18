// Nullable Int? and Long?: null arguments and results, == null and != null with
// smart casts, ?: and !! (NullPointerException), nullable comparisons through
// smart casts, a nullable cursor loop, Int? widening, nullable pairs.

fun orZero(x: Long?): Long = x ?: 0L
fun force(x: Long?): Long = x!!
fun forceInt(x: Int?): Long = x!!.toLong()
fun isNull(x: Long?): Boolean = x == null
fun notNullAndBig(x: Long?): Boolean = x != null && x > 10L
fun nullOrSmall(x: Long?): Boolean = x == null || x < 0L
fun pick(b: Boolean, x: Long): Long? = if (b) x else null
fun pickInt(b: Boolean, x: Int): Int? = if (b) x + 1 else null
fun eqNullable(x: Long?, y: Long?): Boolean = x == y
fun eqNullableInt(x: Int?, y: Int?): Boolean = x != y
fun elvisChain(x: Long?, y: Long?): Long = x ?: y ?: -1L
fun elvisThrow(x: Long?): Long = x ?: throw IllegalArgumentException("null")
fun widenNullable(x: Int?): Long = (x ?: 0).toLong() + 1L

fun cursorSteps(start: Long?, limit: Long): Long {
    var c: Long? = start
    var n = 0L
    while (c != null) {
        n += 1L
        c = if (c < limit) c + 1L else null
    }
    return n
}

fun smartAfterReturn(x: Long?): Long {
    if (x == null) return -1L
    return x + 1L
}

fun nullablePair(x: Long?): Pair<Long?, Long> {
    val p: Pair<Long?, Long> = Pair(x, x ?: 5L)
    return p
}

fun firstOrNull(xs: List<Long>): Long? {
    if (xs.isEmpty()) return null
    return xs[0]
}

// lhl-case: orZero [null]
// lhl-case: orZero [-4]
// lhl-case: force [null]
// lhl-case: force [9223372036854775807]
// lhl-case: forceInt [null]
// lhl-case: forceInt [-2147483648]
// lhl-case: isNull [null]
// lhl-case: isNull [0]
// lhl-case: notNullAndBig [null]
// lhl-case: notNullAndBig [11]
// lhl-case: notNullAndBig [10]
// lhl-case: nullOrSmall [null]
// lhl-case: nullOrSmall [-1]
// lhl-case: nullOrSmall [1]
// lhl-case: pick [true, 3]
// lhl-case: pick [false, 3]
// lhl-case: pickInt [true, 2147483647]
// lhl-case: pickInt [false, 1]
// lhl-case: eqNullable [null, null]
// lhl-case: eqNullable [null, 1]
// lhl-case: eqNullable [1, null]
// lhl-case: eqNullable [1000, 1000]
// lhl-case: eqNullable [-129, -129]
// lhl-case: eqNullableInt [128, 128]
// lhl-case: eqNullableInt [null, 0]
// lhl-case: elvisChain [null, null]
// lhl-case: elvisChain [null, 4]
// lhl-case: elvisChain [3, 4]
// lhl-case: elvisThrow [null]
// lhl-case: elvisThrow [6]
// lhl-case: widenNullable [null]
// lhl-case: widenNullable [2147483647]
// lhl-case: cursorSteps [0, 5]
// lhl-case: cursorSteps [null, 5]
// lhl-case: cursorSteps [9, 5]
// lhl-case: smartAfterReturn [null]
// lhl-case: smartAfterReturn [9223372036854775807]
// lhl-case: nullablePair [null]
// lhl-case: nullablePair [8]
// lhl-case: firstOrNull [[]]
// lhl-case: firstOrNull [[42, 43]]
