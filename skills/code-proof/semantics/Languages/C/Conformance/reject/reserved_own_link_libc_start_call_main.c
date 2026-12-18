// expect-reject: reserved name __libc_start_call_main (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: the C library's startup calls its own.
#include <stdlib.h>
void __libc_start_call_main(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
