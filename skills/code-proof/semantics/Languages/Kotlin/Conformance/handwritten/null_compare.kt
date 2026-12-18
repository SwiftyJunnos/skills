// `x == null` and `x != null` on non-nullable values: legal Kotlin (the compiler
// warns that the result is constant) and always false (true for `!=`), for Int,
// Long, Boolean and List<Long>, with null on either side; the compared value is
// still evaluated.
fun intNull(a: Int): Boolean = a == null
fun longNotNull(a: Long): Boolean = a != null
fun boolNull(b: Boolean): Boolean = null == b
fun listNull(xs: List<Long>): Boolean = xs == null || null != xs

fun countNonNull(a: Int, b: Long, c: Boolean, xs: List<Long>): Int {
    var n = 0
    if (a != null) n += 1
    if (b != null) n += 10
    if (c != null) n += 100
    if (xs != null) n += 1000
    if (a == null || b == null) n = -1
    return n
}
// lhl-case: intNull [0]
// lhl-case: intNull [-2147483648]
// lhl-case: longNotNull [9223372036854775807]
// lhl-case: boolNull [true]
// lhl-case: listNull [[]]
// lhl-case: listNull [[1, 2]]
// lhl-case: countNonNull [5, 6, false, [7]]
