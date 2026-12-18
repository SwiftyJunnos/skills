// Control flow and evaluation order: if/else and when as statements and as values,
// while, do-while (continue goes to the condition), break, continue, early return,
// short-circuit && and ||, left-to-right evaluation of operands and arguments
// against exceptions, require/check/throw of each modelled class, Unit functions,
// destructuring, Pair values, nested blocks and shadowing.

fun boom(n: Long): Long {
    if (n < 0L) throw IllegalStateException("negative")
    return n
}

fun firstThrows(a: Long, b: Long): Long = boom(a) + boom(b)
fun argOrder(a: Long, b: Long): Long = minOf(boom(a), boom(b - 100L))
fun shortAnd(a: Long): Boolean = a > 0L && boom(a - 5L) > 0L
fun shortOr(a: Long): Boolean = a > 0L || boom(a) > 0L

fun classify(n: Long): Long = when {
    n < 0L -> -1L
    n == 0L -> 0L
    n < 10L -> 1L
    else -> 2L
}

fun ifValue(n: Long): Long {
    val a = if (n > 5L) n - 5L else if (n > 2L) n else -n
    var b = 0L
    if (n > 100L) b = 1L
    when {
        n > 50L -> b += 2L
        n > 25L -> b += 3L
    }
    return a + b
}

fun loopSum(n: Long): Long {
    var s = 0L
    var i = 0L
    while (i < n) {
        i++
        if (i == 3L) continue
        if (i > 7L) break
        s += i
    }
    return s
}

fun doLoop(n: Long): Long {
    var s = 0L
    var i = 0L
    do {
        i += 1L
        if (i == 2L) continue
        s += i
    } while (i < n)
    return s
}

fun nested(n: Long): Long {
    var total = 0L
    var i = 0L
    while (i < n) {
        var j = 0L
        while (true) {
            if (j >= i) break
            total += j
            j++
        }
        i++
    }
    return total
}

fun early(xs: List<Long>): Long {
    var i = 0
    while (i < xs.size) {
        if (xs[i] < 0L) return i.toLong()
        i++
    }
    return -1L
}

fun guard(n: Long): Long {
    require(n >= 0L)
    check(n < 1000L)
    if (n == 7L) throw IndexOutOfBoundsException()
    if (n == 8L) throw UnsupportedOperationException("eight")
    if (n == 9L) throw ArithmeticException()
    if (n == 10L) throw NullPointerException()
    if (n == 11L) throw RuntimeException("eleven")
    if (n == 12L) throw IllegalArgumentException()
    return n
}

fun unitWork(n: Long) {
    if (n < 0L) return
    require(n != 3L)
}

fun callsUnit(n: Long): Long {
    unitWork(n)
    unitWork(n + 1L)
    return n
}

fun swap(p: Pair<Long, Long>): Pair<Long, Long> {
    val (a, b) = p
    return b to a
}

fun pairs(a: Long, b: Long?): Pair<Pair<Long, Long>, Long?> {
    val p = swap(Pair(a, a + 1L))
    val q: Pair<Long, Long?> = Pair(p.first, b)
    return Pair(p, q.second)
}

fun shadow(n: Long): Long {
    val x = n
    var r = 0L
    if (n > 0L) {
        val x = n + 100L
        r += x
    }
    return r + x
}

fun mkPair(a: Long): Pair<Long, Long> = Pair(a, -a)

// lhl-case: firstThrows [-1, -2]
// lhl-case: firstThrows [1, -2]
// lhl-case: firstThrows [1, 2]
// lhl-case: argOrder [-1, 5]
// lhl-case: argOrder [1, 5]
// lhl-case: argOrder [1, 105]
// lhl-case: shortAnd [0]
// lhl-case: shortAnd [3]
// lhl-case: shortAnd [9]
// lhl-case: shortOr [1]
// lhl-case: shortOr [-1]
// lhl-case: shortOr [0]
// lhl-case: classify [-5]
// lhl-case: classify [0]
// lhl-case: classify [9]
// lhl-case: classify [10]
// lhl-case: ifValue [1]
// lhl-case: ifValue [3]
// lhl-case: ifValue [30]
// lhl-case: ifValue [60]
// lhl-case: ifValue [200]
// lhl-case: loopSum [10]
// lhl-case: loopSum [2]
// lhl-case: loopSum [0]
// lhl-case: doLoop [0]
// lhl-case: doLoop [5]
// lhl-case: nested [5]
// lhl-case: early [[1, 2, -3, -4]]
// lhl-case: early [[]]
// lhl-case: guard [-1]
// lhl-case: guard [1000]
// lhl-case: guard [7]
// lhl-case: guard [8]
// lhl-case: guard [9]
// lhl-case: guard [10]
// lhl-case: guard [11]
// lhl-case: guard [12]
// lhl-case: guard [13]
// lhl-case: unitWork [-1]
// lhl-case: unitWork [3]
// lhl-case: unitWork [4]
// lhl-case: callsUnit [2]
// lhl-case: callsUnit [3]
// lhl-case: pairs [5, null]
// lhl-case: pairs [9223372036854775807, -1]
// lhl-case: shadow [5]
// lhl-case: shadow [-5]
// lhl-case: mkPair [-9223372036854775808]
