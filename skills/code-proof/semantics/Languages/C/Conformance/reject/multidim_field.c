// expect-reject: multidimensional array
struct m { int a[2][2]; };
int f(struct m x) { return x.a[0][0]; }
