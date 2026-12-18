// expect-reject: unsequenced call
#include <stdint.h>
static int32_t keys[2][8];
static int32_t bump(int i) { keys[0][i] += 1; return i; }
int32_t f(int i) { return keys[0][i] + bump(i); }
