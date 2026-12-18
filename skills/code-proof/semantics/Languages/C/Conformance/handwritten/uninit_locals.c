// Locals declared without an initializer (`T x;`, scalars only) and
// assigned before every read, on every path (C17 6.3.2.1p2: reading one
// before is undefined, and no build of the oracle reports it, so the
// frontend proves the assignment comes first; reject/uninit_*.c).
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

// Both branches assign.
int32_t sign_of(int32_t v) {
  int32_t s;
  if (v < 0) s = -1;
  else if (v == 0) s = 0;
  else s = 1;
  return s;
}

// Assigned in a loop that always runs, left by break.
uint32_t first_bit(uint32_t v) {
  uint32_t i;
  uint32_t bit = 0;
  while (1) {
    if (bit == 32) { i = 32; break; }
    if ((v >> bit) & 1u) { i = bit; break; }
    bit++;
  }
  return i;
}

// A do body always runs once; the condition reads what the body assigned.
int64_t digits(int64_t v) {
  int64_t q;
  int64_t n = 0;
  do {
    q = v / 10;
    n++;
    v = q;
  } while (q != 0);
  return n;
}

// The variable is reassigned in a loop and read after the assignment in
// each iteration; a for loop's own counter declared before it.
int32_t sum_sq(int32_t n) {
  int32_t i;
  int32_t sq;
  int32_t t = 0;
  for (i = 0; i < n; i++) {
    sq = i * i;
    t += sq;
  }
  return t + i;
}

// A block-scope local in a loop body, fresh each iteration.
int32_t alt(int32_t n) {
  int32_t t = 0;
  for (int32_t i = 0; i < n; i++) {
    int32_t d;
    if (i % 2) d = -i;
    else d = i;
    t += d;
  }
  return t;
}

// Returns early on one path; the other assigns.
int32_t clamp_div(int32_t a, int32_t b) {
  int32_t r;
  if (b == 0) return 0;
  r = a / b;
  return r;
}

// A _Bool and a wide type, assigned from expressions that may be undefined.
bool odd_sum(int32_t a, int32_t b) {
  bool o;
  int32_t s;
  s = a + b;
  o = s % 2 != 0;
  return o;
}

// Every path that reaches the read assigns or aborts.
uint8_t pick(int32_t k) {
  uint8_t v;
  if (k == 0) v = 10;
  else if (k == 1) v = 20;
  else abort();
  return v;
}

// Formerly a rejection program (a declaration without an initializer was
// rejected): assigned on one path, never read.
int never_read(int a) {
  int x;
  if (a) x = 1;
  return a;
}

// lhl-case: never_read [0]
// lhl-case: never_read [3]
// lhl-case: sign_of [-5]
// lhl-case: sign_of [0]
// lhl-case: sign_of [7]
// lhl-case: first_bit [0]
// lhl-case: first_bit [8]
// lhl-case: first_bit [2147483648]
// lhl-case: digits [0]
// lhl-case: digits [-9223372036854775808]
// lhl-case: digits [12345]
// lhl-case: sum_sq [0]
// lhl-case: sum_sq [4]
// lhl-case: sum_sq [46341]
// lhl-case: alt [0]
// lhl-case: alt [5]
// lhl-case: clamp_div [7,0]
// lhl-case: clamp_div [-7,2]
// lhl-case: clamp_div [-2147483648,-1]
// lhl-case: odd_sum [1,2]
// lhl-case: odd_sum [2147483647,1]
// lhl-case: pick [0]
// lhl-case: pick [1]
// lhl-case: pick [2]
