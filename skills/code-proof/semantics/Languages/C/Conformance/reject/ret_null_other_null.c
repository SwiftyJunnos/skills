// expect-reject: (result of fill): other than its out-parameter
// A null pointer that is not a null pointer constant (a constant
// expression other than 0 or NULL).
#include <stddef.h>
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { if (x < 0) return (struct bd *)(1 - 1); b->a = x; return b; }
int f(int x) { struct bd t = { 0 }; fill(x, &t); return t.a; }
