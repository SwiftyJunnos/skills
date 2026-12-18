// expect-reject: CoalesceAssignmentExpression
static class P { static long? F(long? a) { a ??= 3; return a; } }
