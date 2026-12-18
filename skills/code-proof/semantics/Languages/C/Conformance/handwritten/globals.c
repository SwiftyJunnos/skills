// Mutable file-scope objects read and written by the functions: a rounding
// mode and sticky exception flags of a soft-float style library, a call
// counter in a struct, a histogram array, a scalar without an initializer
// (zero), `static` and external linkage alike. Each is threaded through the
// translation as state: callees write, callers read back; a case starts from
// the static initializers (each case runs in a fresh process).
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

enum { RND_NEAR_EVEN, RND_MIN_MAG, RND_MIN, RND_MAX };
enum { FLAG_INEXACT = 1, FLAG_UNDERFLOW = 2, FLAG_OVERFLOW = 4, FLAG_INVALID = 16 };

uint8_t rounding_mode = RND_NEAR_EVEN;
static uint8_t exception_flags;
struct stats { int32_t calls; int32_t last; } stats = {0, -1};
static uint32_t hist[4];
bool tininess_before = true;
static int64_t total;

static void raise_flags(uint8_t flags) { exception_flags |= flags; }

// Shift right by `dist` with rounding by the global mode, raising inexact.
static uint32_t shift_round(uint32_t a, int dist) {
  stats.calls++;
  if (dist >= 32) {
    if (a) raise_flags(FLAG_INEXACT | FLAG_UNDERFLOW);
    return 0;
  }
  uint32_t q = a >> dist;
  uint32_t rem = a - (q << dist);
  if (rem) {
    raise_flags(FLAG_INEXACT);
    uint32_t half = dist ? (uint32_t)1 << (dist - 1) : 0;
    switch (rounding_mode) {
      case RND_NEAR_EVEN:
        if (rem > half || (rem == half && (q & 1))) q++;
        break;
      case RND_MAX: q++; break;
      default: break;
    }
  }
  hist[q & 3] += 1;
  stats.last = (int32_t)q;
  return q;
}

static uint32_t add_sat(uint32_t a, uint32_t b) {
  uint32_t s = a + b;
  if (s < a) {
    raise_flags(FLAG_OVERFLOW);
    return rounding_mode == RND_MIN_MAG ? 0xFFFFFFFEu : 0xFFFFFFFFu;
  }
  return s;
}

uint32_t round_with(uint32_t a, int dist, uint8_t mode) {
  rounding_mode = mode;
  exception_flags = 0;
  return shift_round(a, dist);
}

int32_t flags_after(uint32_t a, int dist, uint8_t mode) {
  uint32_t r = round_with(a, dist, mode);
  return (int32_t)(r & 0xFFFF) * 100 + exception_flags;
}

int32_t sticky(uint32_t a, uint32_t b) {
  uint32_t x = shift_round(a, 4);
  uint32_t y = add_sat(x, b);
  uint8_t f = exception_flags;
  raise_flags(0);
  return (int32_t)(y & 0xFFFF) * 100 + f + stats.calls * 1000000;
}

int32_t initial_state(void) {
  return rounding_mode * 1000 + exception_flags * 100 + stats.calls * 10 + stats.last
         + (int32_t)hist[3] + (tininess_before ? 5000 : 0) + (int32_t)total;
}

struct stats counted(int n) {
  for (int i = 0; i < n; i++) {
    uint32_t r = shift_round((uint32_t)i * 3u, 1);
    total += r;
  }
  return stats;
}

uint32_t histogram(int n, int k) {
  for (int i = 0; i < n; i++) shift_round((uint32_t)i, 0);
  if (k < 0 || k > 3) return 99;
  return hist[k];
}

int64_t accumulate(int64_t x) {
  total = total + x;
  total *= 2;
  ++total;
  return total;
}

static void fail_after_write(int x) {
  exception_flags = FLAG_INVALID;
  if (x < 0) abort();
  total = 2147483647;
  total = total * 4294967296 * x;
}

int32_t writes_then_fails(int x) {
  fail_after_write(x);
  return exception_flags + (int32_t)(total >> 32);
}

static bool tiny(uint32_t a) { return tininess_before ? a < 16 : a < 8; }

int32_t mode_toggle(uint32_t a) {
  int32_t r = tiny(a);
  tininess_before = false;
  int32_t t = tiny(a);
  r = r * 10 + t;
  tininess_before = !tininess_before;
  t = tiny(a);
  return r * 10 + t;
}

int32_t in_loop_condition(int n) {
  int32_t steps = 0;
  stats.calls = 0;
  while (stats.calls < n) {
    shift_round(7, 1);
    steps++;
  }
  return steps + stats.calls * 100;
}

// lhl-case: initial_state []
// lhl-case: round_with [7,1,0]
// lhl-case: round_with [5,1,0]
// lhl-case: round_with [6,2,0]
// lhl-case: round_with [7,1,1]
// lhl-case: round_with [7,1,3]
// lhl-case: round_with [1,40,0]
// lhl-case: flags_after [7,1,0]
// lhl-case: flags_after [8,1,0]
// lhl-case: flags_after [1,33,2]
// lhl-case: flags_after [0,33,2]
// lhl-case: sticky [17,1]
// lhl-case: sticky [16,4294967295]
// lhl-case: sticky [4294967295,4294967295]
// lhl-case: counted [0]
// lhl-case: counted [5]
// lhl-case: histogram [10,0]
// lhl-case: histogram [10,3]
// lhl-case: histogram [3,7]
// lhl-case: accumulate [0]
// lhl-case: accumulate [-1]
// lhl-case: accumulate [4611686018427387904]
// lhl-case: writes_then_fails [0]
// lhl-case: writes_then_fails [1]
// lhl-case: writes_then_fails [-1]
// lhl-case: writes_then_fails [5]
// lhl-case: mode_toggle [4]
// lhl-case: mode_toggle [12]
// lhl-case: mode_toggle [20]
// lhl-case: in_loop_condition [0]
// lhl-case: in_loop_condition [4]
