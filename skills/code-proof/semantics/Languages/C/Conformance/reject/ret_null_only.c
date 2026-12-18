// expect-reject: (result of fill): other than one out-parameter (returns 0 of them)
// Returns only NULL: no out-parameter returned.
#include <stddef.h>
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { b->a = x; return NULL; }
int f(int x) { struct bd t = { 0 }; fill(x, &t); return t.a; }
