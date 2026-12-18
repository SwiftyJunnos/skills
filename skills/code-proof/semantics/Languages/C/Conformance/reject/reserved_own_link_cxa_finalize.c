// expect-reject: reserved name __cxa_finalize (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: the startup objects call it at exit.
#include <stdlib.h>
void __cxa_finalize(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
