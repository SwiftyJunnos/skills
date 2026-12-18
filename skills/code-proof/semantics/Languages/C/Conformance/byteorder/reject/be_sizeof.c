// expect-reject: target-dependent
#include <stdint.h>
#include <stddef.h>
static int64_t f(void) { return (int64_t)sizeof(long); }
