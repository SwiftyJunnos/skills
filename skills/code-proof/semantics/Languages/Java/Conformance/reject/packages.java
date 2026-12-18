// expect-reject: packages
// A package declaration puts the class file in a subdirectory (sample/Packaged.class);
// it is rejected right after parsing, before generation and the frame scan
// (the frame scan once crashed on it, exit 1: DIVERGENCES.md 5).
package sample;
class Packaged {
    static long f(long x) { return x; }
}
