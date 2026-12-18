// expect-reject: tuple size
static class P {
    static long F(long a) {
        var t1 = (a, a); var t2 = (t1, t1); var t3 = (t2, t2); var t4 = (t3, t3); var t5 = (t4, t4);
        var t6 = (t5, t5); var t7 = (t6, t6); var t8 = (t7, t7); var t9 = (t8, t8); var t10 = (t9, t9);
        var t11 = (t10, t10); var t12 = (t11, t11); var t13 = (t12, t12); var t14 = (t13, t13);
        return t14.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1.Item1;
    }
}
