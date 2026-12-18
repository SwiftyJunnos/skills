// expect-reject: object size over 65536 bytes
#include <cstdint>
struct Big { int32_t a[4096]; int32_t b[4096]; int32_t c[4096]; int32_t d[4096]; int32_t extra; };
int32_t f(Big x) { return x.extra; }
