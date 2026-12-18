// expect-reject: target-dependent
#include <stdint.h>
static int32_t f(void) { return (int32_t)(0x80000000L); }
