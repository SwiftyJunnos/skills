// expect-reject: comment in a preprocessor directive
// A block comment ending on the directive's line, before the `#`.
int f(void) { return 7; }
/* a comment
   */ #define f g
int g(void) { return 9; }
