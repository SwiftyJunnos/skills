// User functions named like the library functions the slice models: every call
// resolves to the declaration the type checker picked (by its USR), so a frontend
// matching calls by name would translate these as the library operations and
// disagree. A three-argument `max` leaves the two-argument library `max` intact.

func min(_ a: Int, _ b: Int) -> Int { return a + b }
func precondition(_ c: Bool) -> Int { return c ? 1 : 2 }
func max(_ a: Int, _ b: Int, _ c: Int) -> Int { return a }
func useMin(_ a: Int, _ b: Int) -> Int { return min(a, b) }
func usePre(_ n: Int) -> Int { return precondition(n > 0) + 10 }
func useMax(_ a: Int, _ b: Int) -> Int { return max(a, b) }
// lhl-case: useMin [3, 4]
// lhl-case: usePre [0]
// lhl-case: usePre [1]
// lhl-case: useMax [3, 4]
