// expect-reject: array
#include <stdint.h>
static int32_t keys[2][8];
static int32_t first(const int32_t *p) { return p[0]; }
int32_t f(void) { return first(keys[1]); }
