// expect-reject: (result of g): other than one out-parameter
struct bd { int a; };
static struct bd *fill(int x, struct bd *b) { b->a = x; return b; }
static struct bd *g(int x, struct bd *b, struct bd *c) { c->a = 0; if (x) return fill(x, c); return b; }
int f(int x) { struct bd t = { 0 }, u = { 0 }; g(x, &t, &u); return t.a + u.a; }
