// expect-reject: pointer type int * (variable ip)
// A pointer into a member array of a table element (a subobject).
struct s { int a[3]; };
static const struct s t[2] = {{{1,2,3}},{{4,5,6}}};
int f(int i) { const int *ip = t[i].a; return ip[0]; }
