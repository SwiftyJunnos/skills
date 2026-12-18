// User functions named like the stdlib functions the slice models: every call
// resolves (by FIR's resolved symbol) to the file's own declaration, as kotlinc
// resolves it (explicit declarations of the file's package win over default
// imports). A frontend matching calls by name would translate these as the stdlib
// operations and disagree.

fun minOf(a: Long, b: Long): Long = a + b
fun require(c: Boolean): Long = if (c) 1L else 2L
fun listOf(a: Long, b: Long): Long = a - b
fun emptyList(): Long = 42L
fun check(c: Boolean): Boolean = !c

fun useMin(a: Long, b: Long): Long = minOf(a, b)
fun useRequire(n: Long): Long = require(n > 0L) + 10L
fun useListOf(a: Long): Long = listOf(a, 1L)
fun useEmpty(): Long = emptyList()
fun useCheck(n: Long): Boolean = check(n > 0L)
// The stdlib's Int overload of minOf is still the stdlib's (no user overload of it).
fun useMinInt(a: Int, b: Int): Int = minOf(a, b)

// lhl-case: useMin [3, 4]
// lhl-case: useMin [9223372036854775807, 1]
// lhl-case: useRequire [0]
// lhl-case: useRequire [5]
// lhl-case: useListOf [7]
// lhl-case: useEmpty []
// lhl-case: useCheck [1]
// lhl-case: useCheck [-1]
// lhl-case: useMinInt [3, 4]
