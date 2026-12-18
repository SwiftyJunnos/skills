// expect-reject: TupleBinaryOperator
static class P { static bool F(long a) => (a, a) == (1, 1); }
