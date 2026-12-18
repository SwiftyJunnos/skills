// expect-reject: which may not read *p before anything else
#include <stdint.h>
static const int32_t TAB[2] = { 1, 2 };
static uint64_t sz(const int32_t *p) { return sizeof(*p); }
uint64_t f(int32_t i) { return sz(&TAB[i]); }
