// expect-reject: non-ASCII identifier
// A non-ASCII method name (U+03BB): the oracle passes method names through the C
// locale and cannot find it, so identifiers are ASCII only.
class NonAsciiName {
    static long λ() { return 7L; }
    static long f() { return λ(); }
}
