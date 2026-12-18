// expect-reject: division
// Division by zero (ArithmeticException) and MIN_VALUE / -1 are not modelled.
class Division {
    static long half(long a) { return a / 2L; }
}
