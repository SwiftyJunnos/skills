// expect-reject: used other than as *p, p->m or an argument
// A walked pointer stored in a local.
static int first(const int *p) { const int *q = p; return q[0]; }
int f(int i) { int a[2] = {i, i}; return first(a); }
