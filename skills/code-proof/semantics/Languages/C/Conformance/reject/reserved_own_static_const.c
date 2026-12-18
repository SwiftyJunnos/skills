// expect-reject: reserved name __k (C library)
// lhl-implementation
static const int __k = 3;
int f(int a) { return a + __k; }
