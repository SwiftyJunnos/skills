// expect-reject: reserved name div_t (C library)
#include <stdint.h>
static const int32_t div_t = 3;
int f(int a) { return a + div_t; }
