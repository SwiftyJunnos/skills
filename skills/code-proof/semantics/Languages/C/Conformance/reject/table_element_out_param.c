// expect-reject: does not compile
#include <stdint.h>
static const int32_t TAB[2] = { 1, 2 };
static void set(int32_t *p) { *p = 5; }
int32_t f(int32_t i) { set(&TAB[i]); return TAB[i]; }
