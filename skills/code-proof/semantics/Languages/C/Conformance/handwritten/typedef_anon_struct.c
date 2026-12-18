// `typedef struct { ... } T;` (C17 6.7.8p3): an anonymous struct identified
// by its typedef name. Values of it as locals, parameters, results, fields,
// array elements and static const tables; a second typedef name in the same
// declaration and a typedef of the typedef name; sizeof with padding. A
// function whose parameter or result is such a struct is tested through a
// caller (the oracle harness names case types `struct T`).
#include <stdint.h>
#include <stdbool.h>

typedef struct { uint32_t sig; int16_t e; bool neg; } unpacked_t, unpacked2_t;
typedef unpacked_t unpacked3_t;
typedef struct { uint64_t lo, hi; } u128_t;
struct holder { unpacked_t v; u128_t w[2]; };

static const unpacked_t table[3] = { { 1u, 0, false }, { 0x80000000u, -3, true }, { 7u, 100, false } };

static unpacked_t make(uint32_t sig, int16_t e, bool neg) {
  unpacked_t r = { sig, e, neg };
  return r;
}

static unpacked2_t shift(unpacked3_t u, int32_t k) {
  u.sig >>= k;
  u.e = (int16_t)(u.e + k);
  return u;
}

static u128_t add128(u128_t a, u128_t b) {
  u128_t r;
  r.lo = a.lo + b.lo;
  r.hi = a.hi + b.hi + (r.lo < a.lo);
  return r;
}

// Formerly a rejection program, through a caller.
typedef struct { int a; } pt;
int f(pt p) {
  return p.a;
}
int call_f(int a) { pt p = { a }; return f(p); }

int64_t roundtrip(uint32_t sig, int32_t e, bool neg, int32_t k) {
  unpacked_t u = shift(make(sig, (int16_t)e, neg), k);
  return (int64_t)u.sig * 1000 + u.e + (u.neg ? 1 : 0) * 1000000000000;
}

uint64_t carry(uint64_t alo, uint64_t ahi, uint64_t blo, uint64_t bhi, bool high) {
  u128_t a = { alo, ahi }, b = { blo, bhi };
  u128_t r = add128(a, b);
  return high ? r.hi : r.lo;
}

int64_t from_table(int32_t i) {
  return (int64_t)table[i].sig + table[i].e;
}

uint64_t in_holder(uint32_t s, uint64_t x) {
  struct holder h = { { 0u, 0, false }, { { 0u, 0u }, { 0u, 0u } } };
  h.v = make(s, 1, true);
  h.w[0].lo = x;
  h.w[0].hi = 0;
  h.w[1] = h.w[0];
  h.w[1].hi = h.v.sig;
  return h.w[1].hi + h.w[1].lo + h.v.neg;
}

uint64_t sizes(void) {
  return sizeof(unpacked_t) * 100 + sizeof(u128_t) * 10 + sizeof(struct holder) / 8;
}

// lhl-case: call_f [7]
// lhl-case: call_f [-2147483648]
// lhl-case: roundtrip [256, 3, false, 4]
// lhl-case: roundtrip [4294967295, -2, true, 31]
// lhl-case: roundtrip [1, 32767, false, 1]
// lhl-case: roundtrip [1, 0, false, 32]
// lhl-case: carry [18446744073709551615, 0, 1, 0, true]
// lhl-case: carry [18446744073709551615, 0, 1, 0, false]
// lhl-case: carry [5, 18446744073709551615, 7, 1, true]
// lhl-case: from_table [0]
// lhl-case: from_table [1]
// lhl-case: from_table [2]
// lhl-case: from_table [3]
// lhl-case: in_holder [9, 1000]
// lhl-case: in_holder [4294967295, 18446744073709551615]
// lhl-case: sizes []
