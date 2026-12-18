// expect-reject: (result of fill) used
#include <stddef.h>
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { if (x < 0) return NULL; b->a = x; return b; }
int f(int x) { struct bd t = { 0 }; struct bd *p = fill(x, &t); return p != NULL; }
