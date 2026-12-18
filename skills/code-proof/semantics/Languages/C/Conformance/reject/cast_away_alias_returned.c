// expect-reject: pointer type
struct c { int v; int cache; };
struct c *own(const struct c *p) { return (struct c *)p; }
int f(int v) { struct c d = {v, 0}; own(&d); return d.cache; }
