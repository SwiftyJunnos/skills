// expect-reject: reserved name __ubsan_handle_add_overflow (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: defined by the sanitizer runtime of the sanitized build.
#include <stdlib.h>
void __ubsan_handle_add_overflow(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
