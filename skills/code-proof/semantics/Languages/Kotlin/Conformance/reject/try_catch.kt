// expect-reject: try/catch
fun f(xs: List<Long>): Long = try { xs[0] } catch (e: IndexOutOfBoundsException) { -1L }
