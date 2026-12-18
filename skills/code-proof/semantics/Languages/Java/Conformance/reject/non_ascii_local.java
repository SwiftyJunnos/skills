// expect-reject: non-ASCII identifier
// A non-ASCII local variable (U+00E9): every identifier of the tree is checked,
// not only declared method and record names.
class NonAsciiLocal {
    static long f(long x) { long é = x; return é; }
}
