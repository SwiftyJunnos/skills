// expect-reject: (result of fill) used
// Compared with another pointer, not a null constant.
#include <stddef.h>
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { if (x < 0) return NULL; b->a = x; return b; }
static int same(struct bd *b) { struct bd u = { 0 }; return fill(1, &u) == b; }
int f(int x) { struct bd t = { 0 }; return same(&t) + x; }
