// expect-reject: (result of fill): other than its out-parameter of the result's type, without a null guard
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { struct bd d; if (!b) b = &d; b->a = x; return b; }
int f(int x) { struct bd t = { 0 }; fill(x, &t); return t.a; }
