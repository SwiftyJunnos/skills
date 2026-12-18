// expect-reject: null test of a pointer
// A buffer that may be null with a negative length meaning "none".
#include <stdint.h>
#include <stddef.h>
static long count(const uint8_t *s, long n) { if (s == NULL) return -1; return n > 0 ? s[0] : 0; }
long f(long n) { uint8_t b[1] = {1}; return count(b, n); }
