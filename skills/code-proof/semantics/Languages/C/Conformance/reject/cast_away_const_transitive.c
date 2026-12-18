// expect-reject: const object d passed to outer
struct c { int v; int cache; };
static void inner(const struct c *p) { struct c *w = (struct c *)p; w->cache = 1; }
static int outer(const struct c *p) { inner(p); return p->cache; }
int f(int v) {
  const struct c d = {v, 0};
  return outer(&d);
}
