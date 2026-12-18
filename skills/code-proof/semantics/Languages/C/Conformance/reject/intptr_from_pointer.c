// expect-reject: used other than as *p, p->m or an argument
#include <stdint.h>
intptr_t addr(const int *p) { return (intptr_t)p; }
int f(int a) { return (int)addr(&a); }
