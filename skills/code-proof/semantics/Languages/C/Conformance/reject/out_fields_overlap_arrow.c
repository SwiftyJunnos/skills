// expect-reject: the same object passed twice
// `p->in` and `p->in.hi` through a pointer parameter: they overlap.
struct pair { int lo; int hi; };
struct t { int top; struct pair in; };
static void w(struct pair *p, int *q) { p->hi = *q; *q = 3; }
static void g(struct t *p) { w(&p->in, &p->in.hi); }
int f(int a) {
  struct t v = {a, {a, a}};
  g(&v);
  return v.in.hi;
}
