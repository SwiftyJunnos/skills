// Int (32-bit) and Long (64-bit) arithmetic: wrapping at both limits, mixed
// Int/Long operators (the Int operand widened), toInt narrowing to the low 32
// bits, toLong widening after an Int overflow, minOf/maxOf, comparisons,
// increments, compound assignment, constants, unary minus.

fun addL(a: Long, b: Long): Long = a + b
fun subL(a: Long, b: Long): Long = a - b
fun addI(a: Int, b: Int): Int = a + b
fun subI(a: Int, b: Int): Int = a - b
fun negL(a: Long): Long = -a
fun negI(a: Int): Int = -a
fun mixed(a: Int, b: Long): Long = a + b - a
fun mixedCmp(a: Int, b: Long): Boolean = a < b || a.toLong() == b
fun widenLate(a: Int, b: Int): Long = (a + b).toLong()
fun widenEarly(a: Int, b: Int): Long = a.toLong() + b
fun narrow(a: Long): Int = a.toInt()
fun narrowSum(a: Long, b: Int): Int = a.toInt() + b
fun mins(a: Long, b: Long, c: Int, d: Int): Long = minOf(a, b) + maxOf(c, d) - maxOf(a, b) + minOf(c, d)
fun limits(): Long = Long.MAX_VALUE + Int.MAX_VALUE.toLong() + Long.MIN_VALUE + Int.MIN_VALUE
fun intLimits(): Int = Int.MAX_VALUE + 1 + (Int.MIN_VALUE - 1)

fun steps(n: Long): Long {
    var i = n
    i++
    ++i
    i--
    var j = 0
    j += 2147483647
    j += 1
    var k = i
    k -= 3L
    return i + j + k
}

fun postValue(n: Long): Long {
    var i = n
    val a = i++
    val b = ++i
    return b - a
}

fun cmp(a: Long, b: Long): Long {
    var r = 0L
    if (a < b) r += 1
    if (a <= b) r += 10
    if (a > b) r += 100
    if (a >= b) r += 1000
    if (a == b) r += 10000
    if (a != b) r += 100000
    return r
}

fun lits(): Long {
    val a = 2147483647
    val b = -2147483648
    val c = 9223372036854775807L
    val d = -9223372036854775807L
    return a + b + c + d
}

// lhl-case: addL [9223372036854775807, 1]
// lhl-case: addL [-9223372036854775808, -1]
// lhl-case: addL [-9223372036854775808, 9223372036854775807]
// lhl-case: subL [-9223372036854775808, 1]
// lhl-case: subL [0, -9223372036854775808]
// lhl-case: addI [2147483647, 1]
// lhl-case: addI [-2147483648, -1]
// lhl-case: subI [-2147483648, 1]
// lhl-case: subI [5, 7]
// lhl-case: negL [-9223372036854775808]
// lhl-case: negL [5]
// lhl-case: negI [-2147483648]
// lhl-case: negI [0]
// lhl-case: mixed [2147483647, 9223372036854775807]
// lhl-case: mixed [-1, 0]
// lhl-case: mixedCmp [3, 3]
// lhl-case: mixedCmp [-2147483648, -2147483649]
// lhl-case: widenLate [2147483647, 1]
// lhl-case: widenEarly [2147483647, 1]
// lhl-case: narrow [4294967296]
// lhl-case: narrow [4294967297]
// lhl-case: narrow [2147483648]
// lhl-case: narrow [-2147483649]
// lhl-case: narrow [-9223372036854775808]
// lhl-case: narrowSum [2147483647, 1]
// lhl-case: mins [3, -1, 2, 7]
// lhl-case: mins [9223372036854775807, -9223372036854775808, -2147483648, 2147483647]
// lhl-case: limits []
// lhl-case: intLimits []
// lhl-case: steps [9223372036854775806]
// lhl-case: steps [0]
// lhl-case: postValue [9223372036854775806]
// lhl-case: cmp [1, 2]
// lhl-case: cmp [2, 2]
// lhl-case: cmp [3, 2]
// lhl-case: cmp [-9223372036854775808, 9223372036854775807]
// lhl-case: lits []
