// expect-reject: throw of something other than new <unchecked java.lang exception>
// ClassCastException is not among the exception classes the slice throws.
class ThrowOtherClass {
    static long f(long a) {
        throw new ClassCastException("x");
    }
}
