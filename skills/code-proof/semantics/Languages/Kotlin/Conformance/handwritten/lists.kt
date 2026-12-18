// Lists: size/isEmpty/get/subList on every list class the slice makes (ArrayList
// arguments and copies, listOf(e) SingletonList, listOf(a, b, ...) Arrays$ArrayList,
// emptyList()/toList() of nothing EmptyList), with the exception class each throws
// out of range; toList copies; + of lists and elements; equality by elements; an
// owned MutableList with add, +=, addAll (also of itself), set, x[i] = e; copies are
// unaffected by later mutation.

fun getAt(xs: List<Long>, i: Int): Long = xs[i]
fun getCopy(xs: List<Long>, i: Int): Long = xs.toList()[i]
fun getOf2(i: Int): Long = listOf(10L, 20L)[i]
fun getOf3(i: Int): Long = listOf(10L, 20L, 30L).get(i)
fun getOf1(i: Int): Long = listOf(10L)[i]
fun getEmpty(i: Int): Long = emptyList<Long>()[i]
fun getView(xs: List<Long>, a: Int, b: Int, i: Int): Long = xs.subList(a, b)[i]
fun getViewOf2(a: Int, b: Int, i: Int): Long = listOf(1L, 2L).subList(a, b)[i]

fun sub(xs: List<Long>, a: Int, b: Int): List<Long> = xs.subList(a, b)
fun subCopy(xs: List<Long>, a: Int, b: Int): List<Long> = xs.toList().subList(a, b)
fun subOf1(a: Int, b: Int): List<Long> = listOf(5L).subList(a, b)
fun subOf2(a: Int, b: Int): List<Long> = listOf(5L, 6L).subList(a, b)
fun subEmpty(a: Int, b: Int): List<Long> = emptyList<Long>().subList(a, b)
fun subSub(xs: List<Long>, a: Int, b: Int, c: Int, d: Int): List<Long> = xs.subList(a, b).subList(c, d)
fun subOfEmptyView(xs: List<Long>, c: Int, d: Int): List<Long> = xs.subList(0, 0).toList().subList(c, d)

fun sizes(xs: List<Long>): Long {
    val e = emptyList<Long>()
    val one = listOf(3L)
    return xs.size.toLong() + e.size + one.size + (if (xs.isEmpty()) 100L else 0L) + (if (e.isEmpty()) 1000L else 0L)
}

fun plusAll(xs: List<Long>, ys: List<Long>): List<Long> = xs + ys + 7L + listOf(8L, 9L) + emptyList()
fun eqs(xs: List<Long>, ys: List<Long>): Long {
    var r = 0L
    if (xs == ys) r += 1
    if (xs != ys) r += 10
    if (xs == listOf(1L, 2L)) r += 100
    if (xs.subList(0, 0) == emptyList<Long>()) r += 1000
    if (listOf(4L) == xs.toList()) r += 10000
    return r
}

fun build(xs: List<Long>, n: Long): List<Long> {
    val acc = mutableListOf<Long>()
    var i = 0L
    while (i < n) {
        acc.add(i)
        acc += xs
        i += 1
    }
    return acc.toList()
}

fun doubleSelf(xs: List<Long>): List<Long> {
    val m = xs.toMutableList()
    m.addAll(m)
    m += m
    return m.toList()
}

fun setAt(xs: List<Long>, i: Int, e: Long): List<Long> {
    val m = xs.toMutableList()
    m[i] = e
    m.set(0, e + 1)
    return m.toList()
}

fun snapshot(xs: List<Long>): List<Long> {
    val m = mutableListOf(1L, 2L)
    val before = m.toList()
    m.add(3L)
    m.addAll(xs)
    m[0] = 99L
    return before + m.toList() + (m + 4L)
}

fun mutSizes(xs: List<Long>): Long {
    val m = mutableListOf<Long>()
    val e = m.isEmpty()
    m += xs
    return m.size.toLong() + (if (e) 100L else 0L) + (if (m.isEmpty()) 1000L else 0L) + m.size
}

// lhl-case: getAt [[1, 2, 3], 2]
// lhl-case: getAt [[1, 2, 3], 3]
// lhl-case: getAt [[1, 2, 3], -1]
// lhl-case: getAt [[], 0]
// lhl-case: getCopy [[1, 2], 2]
// lhl-case: getCopy [[1], 1]
// lhl-case: getCopy [[1], 0]
// lhl-case: getCopy [[], 0]
// lhl-case: getOf2 [1]
// lhl-case: getOf2 [2]
// lhl-case: getOf2 [-1]
// lhl-case: getOf3 [3]
// lhl-case: getOf1 [1]
// lhl-case: getOf1 [-1]
// lhl-case: getEmpty [0]
// lhl-case: getView [[1, 2, 3], 1, 3, 1]
// lhl-case: getView [[1, 2, 3], 1, 3, 2]
// lhl-case: getView [[1, 2, 3], 1, 1, 0]
// lhl-case: getViewOf2 [0, 1, 1]
// lhl-case: getViewOf2 [0, 2, 1]
// lhl-case: sub [[1, 2, 3], 0, 3]
// lhl-case: sub [[1, 2, 3], 2, 1]
// lhl-case: sub [[1, 2, 3], -1, 9]
// lhl-case: sub [[1, 2, 3], 1, 9]
// lhl-case: sub [[1, 2, 3], 3, 3]
// lhl-case: sub [[], 1, 0]
// lhl-case: subCopy [[], 1, 0]
// lhl-case: subCopy [[], 0, 0]
// lhl-case: subCopy [[], 0, 1]
// lhl-case: subCopy [[4], 1, 0]
// lhl-case: subCopy [[4], 1, 1]
// lhl-case: subOf1 [1, 0]
// lhl-case: subOf1 [0, 2]
// lhl-case: subOf1 [0, 1]
// lhl-case: subOf2 [2, 1]
// lhl-case: subOf2 [-1, 0]
// lhl-case: subEmpty [0, 0]
// lhl-case: subEmpty [1, 0]
// lhl-case: subEmpty [0, 1]
// lhl-case: subEmpty [-1, -1]
// lhl-case: subSub [[1, 2, 3, 4], 1, 4, 1, 3]
// lhl-case: subSub [[1, 2, 3, 4], 1, 4, 2, 1]
// lhl-case: subSub [[1, 2, 3, 4], 1, 4, 0, 4]
// lhl-case: subOfEmptyView [[1, 2], 1, 0]
// lhl-case: subOfEmptyView [[1, 2], 0, 0]
// lhl-case: sizes [[]]
// lhl-case: sizes [[1, 2]]
// lhl-case: plusAll [[1], [2, 3]]
// lhl-case: plusAll [[], []]
// lhl-case: eqs [[1, 2], [1, 2]]
// lhl-case: eqs [[4], [5]]
// lhl-case: eqs [[], []]
// lhl-case: build [[7, 8], 3]
// lhl-case: build [[], 0]
// lhl-case: doubleSelf [[1, 2]]
// lhl-case: doubleSelf [[]]
// lhl-case: setAt [[1, 2, 3], 2, 5]
// lhl-case: setAt [[1, 2, 3], 3, 5]
// lhl-case: setAt [[1, 2, 3], -1, 5]
// lhl-case: setAt [[], 0, 5]
// lhl-case: setAt [[1], 0, 9223372036854775807]
// lhl-case: snapshot [[5, 6]]
// lhl-case: mutSizes [[1, 2, 3]]
// lhl-case: mutSizes [[]]
