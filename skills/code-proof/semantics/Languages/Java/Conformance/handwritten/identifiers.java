// Identifiers near the non-ASCII rejection (reject/non_ascii_*): non-ASCII text in
// comments (λ, é, 𐐀), `$` and `_` in names (not in an entry method: the driver's
// case lines take `\w` names), a Unicode escape that spells an ASCII name
// (\ u0067 without the space is `g`), and a record with `$` in its name.
class Identifiers {
    record A$B(long x_y) {}

    // café λ 𐐀
    static long \u0067(long a$) { return a$ + 1L; }
    static long f_(long n) { long _k = \u0067(n); return _k; }
    static long rec(long v) { A$B r = new A$B(v); return r.x_y(); }
}
// lhl-case: g [41]
// lhl-case: f_ [1]
// lhl-case: rec [7]
