// expect-reject: null test of a pointer
int same(const int *p, const int *q) { return p != q; }
int f(int a, int b) { return same(&a, &b); }
