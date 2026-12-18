// static const file-scope objects used read-only: lookup tables of integer
// types, a struct table, scalar constants. Their initializers are constant
// expressions (literals, casts, arithmetic), folded as the pinned clang
// does; omitted elements are zero; an index outside a table is undefined.
// const locals are ordinary locals clang never lets the program write.
#include <stdint.h>

static const uint16_t days_before[12] = {0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334};
static const int64_t secs_per_day = 24 * 60 * 60;
static const uint32_t masks[] = {0x1u, 0xFFu, 0xFFFFu, 0xFFFFFFFFu, (uint32_t)-2, 1u << 31};
static const int8_t signs[4] = {-128, 127, -1};
static const unsigned char rev4[16] = {0x0, 0x8, 0x4, 0xC, 0x2, 0xA, 0x6, 0xE,
                                       0x1, 0x9, 0x5, 0xD, 0x3, 0xB, 0x7, 0xF};
static const long folded[5] = {-7 / 2, -7 % 2, (long)~0u, (long)(signed char)200, 3000000000 >> 3};
struct step { uint8_t shift; int32_t bias; };
static const struct step steps[3] = {{1, -1}, {4, 100}};
static const _Bool truth[2] = {0, 5};

// Seconds from the start of the year to the first of month m (0..11) of a
// non-leap year, plus d days.
int64_t secs(int m, int d) {
  const int64_t day = days_before[m] + d;
  return day * secs_per_day;
}
uint32_t mask(int i, uint32_t x) { return x & masks[i]; }
int sign(int i) { return signs[i]; }
uint8_t reverse8(uint8_t x) {
  const uint8_t lo = rev4[x & 0xF];
  const uint8_t hi = rev4[x >> 4];
  return (uint8_t)(lo << 4 | hi);
}
long fold(int i) { return folded[i]; }
int32_t apply(int i, int32_t x) { return (x << steps[i].shift) + steps[i].bias; }
int truth_at(int i) { return truth[i]; }

// lhl-case: secs [0,0]
// lhl-case: secs [11,30]
// lhl-case: secs [12,0]
// lhl-case: secs [-1,0]
// lhl-case: mask [3,4294967295]
// lhl-case: mask [4,4294967295]
// lhl-case: mask [5,4294967295]
// lhl-case: mask [6,1]
// lhl-case: sign [0]
// lhl-case: sign [3]
// lhl-case: reverse8 [1]
// lhl-case: reverse8 [202]
// lhl-case: fold [0]
// lhl-case: fold [1]
// lhl-case: fold [2]
// lhl-case: fold [3]
// lhl-case: fold [4]
// lhl-case: apply [0,5]
// lhl-case: apply [1,134217728]
// lhl-case: apply [2,-1]
// lhl-case: apply [1,-1]
// lhl-case: truth_at [1]
