// expect-reject: an out-argument's object named elsewhere in the statement
struct c { int v; int cache; };
int fill(const struct c *p, const struct c *q) { ((struct c *)p)->cache = q->v; return q->cache; }
int f(int v) { struct c d = {v, 0}; return fill(&d, &d); }
