// expect-reject: reserved name __dso_handle (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: defined by the startup object crtbeginS.o.
#include <stdlib.h>
void __dso_handle(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
