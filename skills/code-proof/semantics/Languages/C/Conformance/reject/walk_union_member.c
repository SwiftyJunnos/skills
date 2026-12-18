// expect-reject: argument for the walked pointer parameter
// An array member of a union.
union u { int a[2]; unsigned b[2]; };
static int first(const int *p) { return p[0]; }
int f(int i) { union u v = {{i, 2}}; return first(v.a); }
