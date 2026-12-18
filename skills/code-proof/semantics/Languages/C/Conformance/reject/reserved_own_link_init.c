// expect-reject: reserved name _init (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: defined by the startup object crti.o.
#include <stdlib.h>
void _init(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
