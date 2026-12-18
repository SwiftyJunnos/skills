// expect-reject: line splice
// A line splice between `#` and `define`.
int f(void) { return 7; }
#\
define f g
int g(void) { return 9; }
