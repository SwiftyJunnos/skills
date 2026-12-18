// expect-reject: null test of a pointer
#include <stddef.h>
int get(const int *p) { return p == NULL ? 0 : *p; }
int f(int a) { return get(&a); }
