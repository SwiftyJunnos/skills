// expect-reject: argument for the walked pointer parameter
// An array member reached through a pointer parameter.
struct s { int a[2]; };
static int first(const int *p) { return p[0]; }
static int viaptr(const struct s *q) { return first(q->a); }
int f(int i) { struct s v = {{i, 2}}; return viaptr(&v); }
