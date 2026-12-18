// expect-reject: only T * returning an out-parameter
// A walked pointer returned.
static const int *keep(const int *p) { (void)p[0]; return p; }
int f(int i) { int a[2] = {i, i}; keep(a); return a[0]; }
