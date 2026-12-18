// expect-reject: SwitchStatement
static class P { static long F(long a) { switch (a) { case 1: return 2; default: return 0; } } }
