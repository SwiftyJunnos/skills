// expect-reject: reserved name __lim (C library)
// lhl-implementation
#define __lim 3
int f(int a) { return a + __lim; }
