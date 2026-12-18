// expect-reject: used other than as *p, p->m or an argument
// A walked pointer tested for null.
static int first(const int *p) { return p ? p[0] : 0; }
int f(int i) { int a[1] = {i}; return first(a); }
