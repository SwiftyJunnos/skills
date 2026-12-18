// expect-reject: a pointer to a pointer
// A pointer to a pointer.
static int deep(const int **p) { return p[0][0]; }
int f(int i) { int a[1] = {i}; const int *q = a; return deep(&q); }
