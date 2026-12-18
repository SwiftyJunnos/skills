// expect-reject: pointer type const struct bd * (result of pick): only T *
struct bd { int a; };
static const struct bd *pick(const struct bd *b) { return b; }
int f(int x) { struct bd t = { x }; pick(&t); return t.a; }
