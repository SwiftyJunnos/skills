// static inline functions: internal functions (C17 6.7.4p6: inline is only a
// suggestion for a function with internal linkage). Also `inline static`, a
// static declaration followed by an inline definition, and an inline static
// helper called from another inline static helper.
#include <stdint.h>

static inline int32_t iabs32(int32_t x) {
  return x < 0 ? -x : x;
}

inline static uint32_t rotl(uint32_t x, int r) {
  return (x << r) | (x >> ((32 - r) & 31));
}

static int64_t widen(int32_t a);
inline int64_t widen(int32_t a) {
  return (int64_t)a * 2;
}

static inline int32_t dist(int32_t a, int32_t b) {
  return iabs32(a - b);
}

int32_t use_abs(int32_t x) { return iabs32(x) + 1; }
uint32_t use_rotl(uint32_t x, int r) { return rotl(x, r); }
int64_t use_widen(int32_t a) { return widen(a); }

// Formerly a rejection program (inline rejected).
static inline int g(int a) {
  return a;
}
int f(int a) {
  return g(a);
}

// lhl-case: iabs32 [5]
// lhl-case: iabs32 [-5]
// lhl-case: iabs32 [-2147483648]
// lhl-case: use_abs [2147483647]
// lhl-case: use_abs [-7]
// lhl-case: rotl [2147483649,1]
// lhl-case: use_rotl [1,31]
// lhl-case: use_rotl [305419896,0]
// lhl-case: use_rotl [1,32]
// lhl-case: use_widen [2147483647]
// lhl-case: widen [-2147483648]
// lhl-case: dist [2147483647,-1]
// lhl-case: dist [-3,4]
// lhl-case: f [42]
