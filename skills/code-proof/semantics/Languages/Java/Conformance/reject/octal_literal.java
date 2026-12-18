// expect-reject: numeric literal 010
// 010 is eight: only decimal literals are read.
class OctalLiteral {
    static int eight() { return 010; }
}
