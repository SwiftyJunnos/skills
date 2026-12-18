// expect-reject: argument for the walked pointer parameter
// A static const table passed for a walked pointer.
static const int t[2] = {1, 2};
static int first(const int *p) { return p[1]; }
int f(void) { return first(t); }
