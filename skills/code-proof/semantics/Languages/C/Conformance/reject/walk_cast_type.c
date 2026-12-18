// expect-reject: used other than as *p, p->m or an argument
// A walked pointer cast to another pointer type.
static int lo(const unsigned *p) { return (int)((const unsigned char *)p)[0]; }
int f(unsigned i) { unsigned a[2] = {i, i}; return lo(a); }
