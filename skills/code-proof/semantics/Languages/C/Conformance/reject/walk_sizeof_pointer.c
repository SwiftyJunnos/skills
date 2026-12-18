// expect-reject: used other than as *p, p->m or an argument
// sizeof of the pointer itself.
static int sz(const int *p) { return (int)sizeof p + p[0]; }
int f(int i) { int a[1] = {i}; return sz(a); }
