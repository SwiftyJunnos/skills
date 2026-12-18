// expect-reject: const object d passed to set_cache
struct c { int v; int cache; };
void set_cache(const struct c *p) { ((struct c *)p)->cache = p->v * 2; }
int f(int v) {
  const struct c d = {v, 0};
  set_cache(&d);
  return d.v;
}
