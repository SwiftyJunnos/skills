// expect-reject: used other than as *p, p->m or an argument
struct c { int v; int cache; };
void set(const struct c *p, const struct c *q) {
  struct c *w = (struct c *)p;
  w = (struct c *)q;
  w->cache = 1;
}
int f(int v) { struct c d = {v, 0}; struct c e = {v, 0}; set(&d, &e); return d.cache; }
