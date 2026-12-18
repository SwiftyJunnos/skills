// Object-like #define macros, const locals/params, and sequenced operators.
#include <cstdint>
#include <cstdlib>

#define BIAS 7
#define SCALE 3

int32_t fail_neg(int32_t x) {
  if (x < 0) std::abort();
  return x * SCALE;
}

int32_t guarded(const int32_t x, bool run) {
  const int32_t b = BIAS;
  if (!run) return b;
  return (x >= 0 && fail_neg(x) > 0) ? (x + b) : -b;
}

// lhl-case: guarded [5,true]
// lhl-case: guarded [0,true]
// lhl-case: guarded [-1,true]
// lhl-case: guarded [-1,false]
