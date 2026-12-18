// expect-reject: argument for the walked pointer parameter
// &v.a of a struct field for a walked pointer: p[1] would read v.b.
struct s { int a; int b; };
static int first(const int *p, int i) { return p[i]; }
int f(int i) { struct s v = {1, 2}; return first(&v.a, i); }
