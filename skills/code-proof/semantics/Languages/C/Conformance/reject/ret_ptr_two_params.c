// expect-reject: (result of pick): other than one out-parameter
struct bd { int a; };
static struct bd *pick(int x, struct bd *b, struct bd *c) { b->a = x; c->a = x; if (x) return b; return c; }
int f(int x) { struct bd t = { 0 }, u = { 0 }; pick(x, &t, &u); return t.a + u.a; }
