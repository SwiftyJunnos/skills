// <stdint.h>'s minimum-width and fastest minimum-width integer types (C17
// 7.20.1.2-3). Which type each is is implementation-defined; on the pinned
// glibc x86-64 headers int_leastN_t is intN_t, int_fast8_t is signed char,
// int_fast16_t, int_fast32_t and int_fast64_t are long (the unsigned forms
// alike), so a uint_fast16_t sum does not wrap at 65536 and an
// int_fast32_t product does not overflow at 2^31.
#include <stdint.h>
#include <stdbool.h>

// Formerly rejection programs.
int fast16(int a) {
  int_fast16_t b = a;
  return b;
}
int least8(int a) {
  int_least8_t c = 1;
  return a + c;
}

uint_fast16_t fast16_sum(uint16_t a, uint16_t b) {
  uint_fast16_t s = a;
  s += b;
  return s;
}

uint_least16_t least16_sum(uint16_t a, uint16_t b) {
  uint_least16_t s = a;
  s += b;
  return s;
}

int_fast32_t fast32_mul(int32_t a, int32_t b) {
  int_fast32_t p = a;
  return p * b;
}

int_least32_t least32_mul(int32_t a, int32_t b) {
  int_least32_t p = a;
  return p * b;
}

uint_fast8_t fast8_wrap(uint8_t a) {
  uint_fast8_t x = a;
  x += 200;
  return x;
}

int_least8_t least8_narrow(int32_t a) {
  return (int_least8_t)a;
}

int_fast64_t fast64_neg(int64_t a) {
  int_fast64_t x = a;
  return -x;
}

uint_least64_t least64_wrap(uint64_t a) {
  uint_least64_t x = a;
  return x + 1u;
}

uint64_t sizes(void) {
  return sizeof(int_least8_t) + 10 * sizeof(int_least16_t) + 100 * sizeof(uint_least32_t) +
         1000 * sizeof(int_least64_t) + 10000 * sizeof(uint_fast8_t) + 100000 * sizeof(int_fast16_t) +
         1000000 * sizeof(uint_fast32_t) + 10000000 * sizeof(int_fast64_t);
}

bool fast16_is_wide(void) {
  int_fast16_t m = 32767;
  m += 1;
  return m > 32767;
}

// lhl-case: fast16 [-5]
// lhl-case: least8 [41]
// lhl-case: fast16_sum [65535, 1]
// lhl-case: fast16_sum [40000, 40000]
// lhl-case: least16_sum [65535, 1]
// lhl-case: least16_sum [40000, 40000]
// lhl-case: fast32_mul [65536, 65536]
// lhl-case: fast32_mul [-2147483648, -1]
// lhl-case: least32_mul [65536, 65536]
// lhl-case: least32_mul [3, -4]
// lhl-case: fast8_wrap [100]
// lhl-case: fast8_wrap [55]
// lhl-case: least8_narrow [200]
// lhl-case: least8_narrow [-129]
// lhl-case: fast64_neg [5]
// lhl-case: fast64_neg [-9223372036854775808]
// lhl-case: least64_wrap [18446744073709551615]
// lhl-case: sizes []
// lhl-case: fast16_is_wide []
