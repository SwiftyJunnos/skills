// expect-reject: argument for the walked pointer parameter
// A global array passed: the callee could also reach it by name.
static int g[2];
static int first(const int *p) { return p[0]; }
int f(int i) { g[0] = i; return first(g); }
