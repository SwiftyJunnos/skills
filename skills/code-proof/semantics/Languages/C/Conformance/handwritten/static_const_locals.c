// Block-scope `static const` objects: lookup tables inside a function, with
// the same rules as file-scope ones (constant initializers folded as the
// pinned clang does, read-only, an index outside the array is undefined).
// The initializer is evaluated once, before the program starts, so every
// entry of the block sees the same table; two functions may each have a
// table of the same name; a block-scope table may shadow a file-scope one.
#include <stdint.h>
#include <stdbool.h>

static const int32_t days[4] = {31, 28, 31, 30};

int32_t month_days(int32_t m, bool leap) {
  static const int32_t days[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
  return days[m] + (m == 1 && leap);
}

int32_t outer_days(int32_t m) {
  return days[m];
}

int64_t secs_before(int32_t m) {
  static const int64_t secs_through_month[] = {
    0, 31 * 86400, 59 * 86400, 90 * 86400, 120 * 86400, 151 * 86400,
    181 * 86400, 212 * 86400, 243 * 86400, 273 * 86400, 304 * 86400, 334 * 86400
  };
  return secs_through_month[m];
}

struct pair { int32_t lo; int32_t hi; };

int32_t span(int32_t i) {
  int32_t s = 0;
  for (int32_t k = 0; k < 2; k++) {
    static const struct pair ranges[3] = {{1, 5}, {-3, 3}};
    s += ranges[i].hi - ranges[i].lo;
  }
  return s;
}

int32_t nibble(int32_t x) {
  if (x < 0) {
    static const uint8_t rev[4] = {0, 2, 1, 3};
    return rev[-x];
  }
  static const uint8_t rev[4] = {3, 1, 2, 0};
  return rev[x];
}

int32_t scalar(int32_t a) {
  static const int32_t k = 7 * 3, m = -1;
  return a * k + m;
}

// lhl-case: month_days [1,true]
// lhl-case: month_days [1,false]
// lhl-case: month_days [11,false]
// lhl-case: month_days [12,false]
// lhl-case: month_days [-1,true]
// lhl-case: outer_days [3]
// lhl-case: outer_days [4]
// lhl-case: secs_before [0]
// lhl-case: secs_before [11]
// lhl-case: secs_before [12]
// lhl-case: span [0]
// lhl-case: span [1]
// lhl-case: span [2]
// lhl-case: span [3]
// lhl-case: nibble [1]
// lhl-case: nibble [-1]
// lhl-case: nibble [-4]
// lhl-case: nibble [4]
// lhl-case: scalar [2]
// lhl-case: scalar [102261127]

// Formerly a rejection program (rejected as a static local before
// this slice), now translated.
int f(int i) {
  static const int t[2] = {4, 5};
  return t[i];
}

// lhl-case: f [1]
// lhl-case: f [2]
