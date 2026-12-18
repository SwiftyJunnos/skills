// Bindings and scopes: several names in one let/var, var tuple destructuring,
// typed bindings, _ bindings (evaluated, discarded), guard-let names after the
// guard, shadowing in if/for/repeat scopes, an if-let rebinding the same name.

func a(_ n: Int) -> Int { let x = 1, y = 2; var z = 3, w = 4; z += w; return x + y + z }
func b(_ n: Int) -> Int { var (p, q) = (n, 2); p += q; return p }
func c(_ o: Int?) -> Int { guard let v = o else { return 0 }; let w = v + 1; return w }
func d(_ n: Int) -> Int { var s = 0; if n > 0 { let s = 5; _ = s }; s += 1; return s }
func e(_ n: Int) -> Int { var t = 0; for t2 in 0..<n { let t = t2; _ = t }; t += 1; return t }
func f(_ n: Int) -> Int { let x: Int = n, y: Int? = nil; return x + (y ?? 7) }
func g(_ o: Int?) -> Int { if let o = o { return o + 1 }; return -1 }
func k(_ n: Int) -> Int { precondition(n != 9); return n }
func h(_ n: Int) -> Int { var r = 0; repeat { let r2 = r; r = r2 + 1 } while r < n; return r }
// lhl-case: a [0]
// lhl-case: b [5]
// lhl-case: c [null]
// lhl-case: c [4]
// lhl-case: d [1]
// lhl-case: e [3]
// lhl-case: f [1]
// lhl-case: g [null]
// lhl-case: g [2]
// lhl-case: h [3]
func a2(_ n: Int) -> Int { let _ = k(n); let y = n + 1; return y }
func b2(_ n: Int) -> Int { let (_, z) = (k(n), 3); return z }
// lhl-case: a2 [1]
// lhl-case: a2 [9]
// lhl-case: b2 [9]
// lhl-case: b2 [2]
