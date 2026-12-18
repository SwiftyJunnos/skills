// expect-reject: an out-argument's object named elsewhere in the statement
struct c { int v; int cache; };
int get(const struct c *p) { struct c *w = (struct c *)p; w->cache = 7; return 1; }
int g(const struct c *p) {
  struct c *w = (struct c *)p;
  return get(p) + w->cache;
}
int f(int v) { struct c d = {v, 0}; return g(&d); }
