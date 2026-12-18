// expect-reject: unsequenced call and operation that may fail
// -MIN overflows (undefined, C17 6.5p5): the constant negation may fail, so
// its order against a call that may abort matters.
#include <stdlib.h>
enum { MIN = -2147483647 - 1 };
static int must_pos(int x) { if (x < 0) abort(); return x; }
int f(int x) { return must_pos(x) + -MIN; }
