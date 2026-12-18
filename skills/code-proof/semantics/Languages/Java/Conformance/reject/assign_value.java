// expect-reject: assignment used as a value
class AssignValue {
    static long f(long a) { long b; long c = (b = a); return c; }
}
