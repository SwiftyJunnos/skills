// Plain `char` values and arrays: signed on the pinned target
// (-fsigned-char, implementation-defined C17 6.2.5p15), so a char holds
// -128..127, converts to and from int as signed char does (an out-of-range
// value wraps modulo 256, implementation-defined, the pin's choice), and
// promotes to int. Character and string literals stay outside the slice:
// tables of small integers.
#include <stdint.h>

static const char month_len_minus_28[12] = {3, 0, 3, 2, 3, 2, 3, 3, 2, 3, 2, 3};
static const char signs[4] = {-1, 0, 1, -128};
static const char wrapped[3] = {(char)200, (char)-129, (char)255};

int32_t month_len(int32_t m) {
  return 28 + month_len_minus_28[m];
}

int32_t sign(int32_t i) {
  return signs[i];
}

int32_t wrap(int32_t i) {
  return wrapped[i];
}

char to_char(int32_t a) {
  return (char)a;
}

int32_t from_char(char c) {
  return c * 2;
}

char add_chars(char a, char b) {
  char r = a + b;
  return r;
}

int32_t char_neg(char c) {
  return -c;
}

uint32_t to_unsigned(char c) {
  return (uint32_t)c;
}

char incr(char c) {
  c++;
  return c;
}

int32_t local_table(int32_t i) {
  static const char deltas[2][3] = {{1, -2, 3}, {-4, 5, -6}};
  char acc = 0;
  for (int32_t j = 0; j < 3; j++) {
    acc += deltas[i][j];
  }
  return acc;
}

int64_t sizes(void) {
  return (int64_t)sizeof(char) * 100 + (int64_t)sizeof month_len_minus_28;
}

struct rec { char tag; int32_t v; };

struct rec mk(char tag, int32_t v) {
  struct rec r = {tag, v};
  return r;
}

// lhl-case: month_len [1]
// lhl-case: month_len [11]
// lhl-case: month_len [12]
// lhl-case: sign [0]
// lhl-case: sign [3]
// lhl-case: wrap [0]
// lhl-case: wrap [1]
// lhl-case: wrap [2]
// lhl-case: to_char [65]
// lhl-case: to_char [200]
// lhl-case: to_char [-129]
// lhl-case: to_char [2147483647]
// lhl-case: from_char [-128]
// lhl-case: from_char [127]
// lhl-case: add_chars [100,100]
// lhl-case: add_chars [-128,-1]
// lhl-case: add_chars [1,2]
// lhl-case: char_neg [-128]
// lhl-case: to_unsigned [-1]
// lhl-case: to_unsigned [127]
// lhl-case: incr [127]
// lhl-case: incr [-1]
// lhl-case: local_table [0]
// lhl-case: local_table [1]
// lhl-case: local_table [2]
// lhl-case: sizes []
// lhl-case: mk [-5,3]
// lhl-case: mk [127,-1]

// Formerly rejection programs (plain char was outside the slice), now
// translated, renamed apart.
char char_type_f(char c) {
  return c;
}

int char_cast_f(int a) {
  return (char)a;
}

static const char digits[3] = {1, 2, 3};
int static_const_char_f(int i) {
  return digits[i];
}

int sizeof_char_f(int a) {
  return (int)sizeof(char) + a;
}

// lhl-case: char_type_f [-7]
// lhl-case: char_cast_f [384]
// lhl-case: static_const_char_f [2]
// lhl-case: static_const_char_f [3]
// lhl-case: sizeof_char_f [1]
// lhl-case: sizeof_char_f [2147483647]
