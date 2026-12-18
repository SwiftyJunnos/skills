// expect-reject: javac
class JavacError {
    static long f(int a) { long b = a; int c = b; return c; }
}
