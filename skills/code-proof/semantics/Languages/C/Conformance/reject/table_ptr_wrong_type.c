// expect-reject: pointer conversion (BitCast cast
// A pointer of another element type (through a cast).
#include <stdint.h>
static const int32_t t[2][2] = {{1, 2}, {3, 4}};
int f(int i) { const uint32_t *ip = (const uint32_t *)t[i]; return (int)ip[0]; }
