// expect-reject: only T * and const T *
struct c { int v; int cache; };
void set(const struct c *p) { ((volatile struct c *)p)->cache = 1; }
int f(int v) { struct c d = {v, 0}; set(&d); return d.cache; }
