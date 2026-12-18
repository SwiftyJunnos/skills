// Bit-fields of int and unsigned int (C17 6.7.2.1): a store wraps an
// unsigned field modulo 2^width (6.3.1.3p2) and a signed one to its width in
// two's complement (implementation-defined, 6.3.1.3p3: the pinned clang
// truncates).
// A narrow unsigned field promotes to int (6.3.1.1p2), so arithmetic on an
// `unsigned : 31` field can overflow int.
#include <stdint.h>

typedef unsigned int uint;

struct date { unsigned year : 16; unsigned month : 4; unsigned day : 5; signed int dst : 2; };
struct wide { unsigned a : 31; uint b : 32; signed int s : 4; signed t : 1; unsigned w; };

static const struct date epoch = {1970, 1, 1, -1};
static const struct date wrapped = {65537, 17, 33, 3};

struct date mk(int y, int m, int d, int s) {
  struct date x = {y, m, d, s};
  return x;
}

int set_year(int y) {
  struct date x = epoch;
  x.year = y;
  return x.year;
}

int set_dst(int v) {
  struct date x = epoch;
  x.dst = v;
  return x.dst;
}

struct date incr(int y, int m, int d, int s) {
  struct date x = {y, m, d, s};
  x.year++;
  x.month += 1;
  x.day--;
  x.dst++;
  return x;
}

int shifts(int y) {
  struct date x = {0, 0, 0, 0};
  x.year = y;
  x.year <<= 4;
  x.month = y;
  x.month >>= 1;
  return x.year * 100 + x.month;
}

int consts(int i) {
  struct date x = i ? wrapped : epoch;
  return x.year * 100000 + x.month * 1000 + x.day * 10 + x.dst;
}

int wide_a(int k) {
  struct wide v = {2147483647u, 0, 0, 0, 0};
  v.a += k;
  return v.a;
}

int64_t wide_b(int64_t k) {
  struct wide v = {0, 4294967295u, 0, 0, 0};
  v.b += (uint)k;
  return v.b;
}

int one_bit(int k) {
  struct wide v = {0, 0, 0, 0, 0};
  v.t = k;
  v.s = -k;
  return v.t * 100 + v.s;
}

// A field of a struct out-parameter.
void bump(struct date *p) {
  p->day += 30;
  p->dst = p->day;
}

struct date bumped(int d) {
  struct date x = {2000, 2, 0, 0};
  x.day = d;
  bump(&x);
  return x;
}

// lhl-case: mk [2024,12,31,1]
// lhl-case: mk [65536,16,32,2]
// lhl-case: mk [-1,-1,-1,-3]
// lhl-case: set_year [65535]
// lhl-case: set_year [65536]
// lhl-case: set_year [-2]
// lhl-case: set_dst [1]
// lhl-case: set_dst [2]
// lhl-case: set_dst [-2]
// lhl-case: set_dst [-3]
// lhl-case: set_dst [2147483647]
// lhl-case: incr [65535,15,0,1]
// lhl-case: incr [1,1,1,-2]
// lhl-case: shifts [4097]
// lhl-case: shifts [31]
// lhl-case: consts [0]
// lhl-case: consts [1]
// lhl-case: wide_a [0]
// lhl-case: wide_a [1]
// lhl-case: wide_a [-2147483647]
// lhl-case: wide_b [1]
// lhl-case: wide_b [4294967295]
// lhl-case: one_bit [1]
// lhl-case: one_bit [2]
// lhl-case: one_bit [9]
// lhl-case: bumped [1]
// lhl-case: bumped [2]
