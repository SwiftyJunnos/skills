// expect-reject: argument for the walked pointer parameter
// A walked pointer to an element of a nested array.
static int first(const int *p) { return p[0]; }
int f(int i) { int a[2][2] = {{i, 1}, {2, 3}}; return first(a[1]); }
