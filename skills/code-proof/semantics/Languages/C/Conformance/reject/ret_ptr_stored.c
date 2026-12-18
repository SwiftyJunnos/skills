// expect-reject: (result of fill) used
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { b->a = x; return b; }
int f(int x) { struct bd t = { 0 }; struct bd *p = fill(x, &t); return p->a; }
