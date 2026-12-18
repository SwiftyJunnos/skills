// expect-reject: reserved name _start (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: the entry point, defined by the startup object Scrt1.o.
#include <stdlib.h>
void _start(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
