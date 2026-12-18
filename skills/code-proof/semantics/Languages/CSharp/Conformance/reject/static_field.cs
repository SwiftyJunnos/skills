// expect-reject: FieldDeclaration
static class P { static long counter; static long F() { counter = counter + 1; return counter; } }
