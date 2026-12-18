// expect-reject: target-dependent type
#include <stdint.h>
static int64_t f(int32_t a) { long x = a; return x * 4294967296LL; }
