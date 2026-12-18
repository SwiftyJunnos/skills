// expect-reject: tuple size
// 65 scalar fields; a 14-level nest of pairs (16384 fields, 128 KiB) makes the
// pinned JIT throw InvalidProgramException where Lean would compute a value.
static class P {
    static long F(long a) {
        var t1 = (a, a, a, a);
        var t2 = (t1, t1, t1, t1);
        var t3 = (t2, t2, t2, t2, a);
        return t3.Item5;
    }
}
