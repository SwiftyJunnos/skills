// expect-reject: type java.lang.Integer
// Integer boxes are outside the slice (their cache follows -XX:AutoBoxCacheMax).
class IntegerBox {
    static Integer one() { return 1; }
}
