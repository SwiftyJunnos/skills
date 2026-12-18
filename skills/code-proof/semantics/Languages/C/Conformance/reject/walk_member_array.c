// expect-reject: argument for the walked pointer parameter
// An array member: the sanitized build does not see an index past it into
// the next member, so only whole objects are passed.
struct s { int a[2]; int b; };
static int first(const int *p, int i) { return p[i]; }
int f(int i) { struct s v = {{1, 2}, 3}; return first(v.a, i); }
