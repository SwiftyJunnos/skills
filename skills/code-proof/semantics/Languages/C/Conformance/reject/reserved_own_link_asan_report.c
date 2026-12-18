// expect-reject: reserved name __asan_report_load4 (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: defined by the sanitizer runtime of the sanitized build.
#include <stdlib.h>
void __asan_report_load4(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
