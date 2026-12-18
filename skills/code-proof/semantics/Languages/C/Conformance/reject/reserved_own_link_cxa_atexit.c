// expect-reject: reserved name __cxa_atexit (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: the sanitizer runtime registers its exit handlers with it.
#include <stdlib.h>
void __cxa_atexit(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
