// A cursor-paging idiom: a window function returning a Pair (the
// chunk, a copied subList, and the next start, null at the end) and a collector
// that loops until the start is null, appending each chunk to an owned MutableList.
// `windowAfter` skips one item per window (next = stop + 1), `windowAt` does not
// (next = stop). Start and width are Longs narrowed with toInt() for subList.

fun windowAt(items: List<Long>, from: Long, width: Long): Pair<List<Long>, Long?> {
    val stop = minOf(from + width, items.size.toLong())
    val chunk = items.subList(from.toInt(), stop.toInt()).toList()
    val next: Long? = if (stop < items.size.toLong()) stop else null
    return Pair(chunk, next)
}

fun windowAfter(items: List<Long>, from: Long, width: Long): Pair<List<Long>, Long?> {
    val stop = minOf(from + width, items.size.toLong())
    val chunk = items.subList(from.toInt(), stop.toInt()).toList()
    val next: Long? = if (stop < items.size.toLong()) stop + 1 else null
    return Pair(chunk, next)
}

fun gatherAt(items: List<Long>, width: Long): List<Long> {
    require(width >= 1)
    val acc = mutableListOf<Long>()
    var from: Long? = 0
    while (from != null) {
        val (chunk, next) = windowAt(items, from, width)
        acc += chunk
        from = next
    }
    return acc.toList()
}

fun gatherAfter(items: List<Long>, width: Long): List<Long> {
    require(width >= 1)
    val acc = mutableListOf<Long>()
    var from: Long? = 0
    while (from != null) {
        val (chunk, next) = windowAfter(items, from, width)
        acc += chunk
        from = next
    }
    return acc.toList()
}

// The number of windows the collector visits.
fun countWindows(items: List<Long>, width: Long): Long {
    if (width < 1) throw IllegalArgumentException("width must be >= 1")
    var n = 0L
    var from: Long? = 0L
    while (from != null) {
        val w = windowAt(items, from, width)
        n += 1
        from = w.second
    }
    return n
}

// lhl-case: gatherAt [[0, 1], 1]
// lhl-case: gatherAfter [[0, 1], 1]
// lhl-case: gatherAt [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: gatherAt [[0, 1, 2, 3, 4, 5], 4]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 4]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4, 5], 2]
// lhl-case: gatherAt [[], 3]
// lhl-case: gatherAfter [[], 3]
// lhl-case: gatherAt [[0, 1], 0]
// lhl-case: gatherAfter [[0, 1], 0]
// lhl-case: gatherAt [[0, 1], -1]
// lhl-case: gatherAfter [[0, 1], -1]
// lhl-case: gatherAt [[7], 9223372036854775807]
// lhl-case: gatherAt [[9223372036854775807, -9223372036854775808], 1]
// lhl-case: windowAt [[0, 1], 0, 1]
// lhl-case: windowAfter [[0, 1], 0, 1]
// lhl-case: windowAt [[0, 1], 2, 1]
// lhl-case: windowAt [[0, 1], 3, 1]
// lhl-case: windowAfter [[0, 1], 3, 1]
// lhl-case: windowAt [[0, 1], -1, 1]
// lhl-case: windowAt [[0, 1], 1, 0]
// lhl-case: windowAt [[0, 1], 1, -1]
// lhl-case: windowAt [[0, 1], 4294967296, 1]
// lhl-case: windowAt [[0, 1], 4294967297, 1]
// lhl-case: windowAt [[0, 1, 2], 1, 9223372036854775807]
// lhl-case: windowAt [[0, 1, 2], 9223372036854775807, 1]
// lhl-case: windowAt [[], 0, 5]
// lhl-case: windowAt [[], 1, 5]
// lhl-case: countWindows [[0, 1, 2, 3, 4], 2]
// lhl-case: countWindows [[], 2]
// lhl-case: countWindows [[1], 0]
