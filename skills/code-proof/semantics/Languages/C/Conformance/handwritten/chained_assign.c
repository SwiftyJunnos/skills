// Chained assignment as a statement, `a = b = e;` (and `a = b = c = e;`):
// `b = e` runs, then `a` gets the value of `b` after it, converted to `a`'s
// type (C17 6.5.16p3). The targets: local variables and fields of a struct
// behind a pointer parameter (copy-in/copy-out), as in MariaDB's
// `ltime->year= ltime->month= ltime->day= 0;`.
#include <stdint.h>

struct tm3 { unsigned int year, month, day; int neg; unsigned char tag; };

// Fields of one struct through a pointer parameter, a chain of three.
static int zero_date(struct tm3 *t, int *cut) {
  *cut = 0;
  t->year = t->month = t->day = 0;
  t->neg = t->tag = 7;
  return (int)(t->year + t->month + t->day) + t->neg + t->tag;
}

int64_t date_case(int64_t y, int64_t m, int64_t d) {
  struct tm3 t = { (unsigned)y, (unsigned)m, (unsigned)d, -1, 0 };
  int cut = 5;
  int r = zero_date(&t, &cut);
  return r * 1000 + cut + (int64_t)t.year + t.month + t.day;
}

// Conversions along the chain: the value of `c = v` is `c` after the
// store (an unsigned char keeps v mod 256), and `i` gets that value.
int32_t narrow(int32_t v) {
  unsigned char c;
  int32_t i;
  i = c = v;
  return i * 1000 + c;
}

// Signed narrowing (the pinned conversion: modulo 2^8), then widening.
int64_t narrow_signed(int32_t v) {
  int8_t c;
  int64_t w;
  w = c = (int8_t)v;
  return w;
}

// _Bool in the middle: any nonzero value stores 1, and 1 goes on.
int32_t through_bool(int32_t v) {
  _Bool b;
  int32_t i;
  i = b = v;
  return i + 10 * b;
}

// The right operand reads a target: it is evaluated before either store.
int32_t reads_target(int32_t a0) {
  int32_t a = a0, b = 0;
  a = b = a + 1;
  return a * 100 + b;
}

// An unsigned long long chain into an unsigned int (wraps), then into long long.
int64_t wide(uint64_t v) {
  unsigned int u;
  long long q;
  q = u = v;
  return q;
}

// Overflow in the right operand is undefined, as for a single assignment.
int32_t overflow(int32_t x) {
  int32_t a, b;
  a = b = x + 1;
  return a + b - 2 * x;
}

// lhl-case: date_case [2024,5,17]
// lhl-case: date_case [0,0,0]
// lhl-case: narrow [300]
// lhl-case: narrow [-1]
// lhl-case: narrow [255]
// lhl-case: narrow_signed [200]
// lhl-case: narrow_signed [-129]
// lhl-case: through_bool [0]
// lhl-case: through_bool [-5]
// lhl-case: reads_target [41]
// lhl-case: reads_target [-1]
// lhl-case: wide [18446744073709551615]
// lhl-case: wide [4294967296]
// lhl-case: wide [7]
// lhl-case: overflow [5]
// lhl-case: overflow [2147483647]
