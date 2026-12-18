// expect-reject: used other than as *p, p->m or an argument
struct c { int v; int cache; };
void set(const struct c *p) { static struct c *w; w = (struct c *)p; w->cache = 1; }
int f(int v) { struct c d = {v, 0}; set(&d); return d.cache; }
