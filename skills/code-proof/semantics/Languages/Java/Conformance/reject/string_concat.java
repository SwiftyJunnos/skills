// expect-reject: type java.lang.String
class StringConcat {
    static long f(long a) {
        String s = "a" + a;
        return a;
    }
}
