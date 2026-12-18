// expect-reject: imports
import kotlin.comparisons.minOf as smallest
fun f(a: Long): Long = smallest(a, 1L)
