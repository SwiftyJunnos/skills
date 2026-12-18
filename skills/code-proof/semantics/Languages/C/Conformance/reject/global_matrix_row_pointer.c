// expect-reject: pointer type
#include <stdint.h>
static int32_t keys[2][8];
int32_t f(int i) { int32_t *row = keys[1]; return row[i]; }
