// expect-reject: address of
#include <stdint.h>
static int32_t keys[2][8];
static void set(int32_t *p) { *p = 1; }
int32_t f(void) { set(&keys[1][2]); return keys[1][2]; }
