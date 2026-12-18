// expect-reject: target-dependent type
#include <stdint.h>
static int32_t f(int32_t a) { char c = (char)a; return c; }
