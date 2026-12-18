// expect-reject: reserved name __gmon_start__ (a symbol of the pinned toolchain's link)
// lhl-implementation
// A function named like a symbol of the pinned link: the startup code calls it when it is defined.
#include <stdlib.h>
void __gmon_start__(void) { abort(); }
int f(int x) { return x; }
// lhl-case: f [1]
