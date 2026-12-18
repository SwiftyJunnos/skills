// expect-reject: (result of fill) used
// The result returned as an int (a pointer-to-integer conversion, not a
// null test).
#include <stddef.h>
#include <stdint.h>
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { if (x < 0) return NULL; b->a = x; return b; }
static intptr_t addr(int x, struct bd *b) { return (intptr_t)fill(x, b); }
int f(int x) { struct bd t = { 0 }; intptr_t r = addr(x, &t); return t.a + (r != 0); }
