// expect-reject: a call with an out-parameter in a loop condition or a conditional operand
// The null test in a && right operand: the call is conditional.
#include <stddef.h>
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { if (x < 0) return NULL; b->a = x; return b; }
int f(int x) { struct bd t = { 0 }; if (x > 5 && fill(x, &t)) return t.a; return 0; }
