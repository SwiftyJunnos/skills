// expect-reject: exception constructor arguments other than one string literal
class ThrowCause {
    static long f(long a) {
        throw new IllegalArgumentException("x", null);
    }
}
