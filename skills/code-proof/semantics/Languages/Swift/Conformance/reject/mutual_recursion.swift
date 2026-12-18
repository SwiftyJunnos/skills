// expect-reject: recursion
func ping(_ n: Int) -> Int { return n <= 0 ? 0 : pong(n - 1) }
func pong(_ n: Int) -> Int { return ping(n) }
