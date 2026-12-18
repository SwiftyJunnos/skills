// expect-reject: comment in a preprocessor directive
// A comment between `#` and `define` (review finding: the harness once missed
// this macro, so its call of f ran g).
int f(void) { return 7; }
# /* a comment */ define f g
int g(void) { return 9; }
