// expect-reject: the name IllegalArgumentException is reserved
class ShadowException {
    record IllegalArgumentException(long a) {}
    static long f() { return 1L; }
}
