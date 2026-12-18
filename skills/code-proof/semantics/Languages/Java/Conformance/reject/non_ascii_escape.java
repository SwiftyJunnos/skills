// expect-reject: non-ASCII identifier
// A method named by Unicode escapes (\ uD801\ uDC00 without the spaces, U+10400):
// the check reads the name javac resolved, not the raw ASCII source text.
class NonAsciiEscape {
    static long \uD801\uDC00() { return 7L; }
    static long f() { return \uD801\uDC00(); }
}
