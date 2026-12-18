// Unions read through another member than the one last written (C17
// 6.5.2.3p3, note 97): the object representation reinterpreted, as clang on
// x86-64 (little endian). The double-word shape of a soft-arithmetic
// library (`union { int64_t all; struct { uint32_t low, high; } s; }`, an
// anonymous struct type of a named member), integer members of different
// sizes, an array member indexed, compound assignment and ++ through a
// member, initializers naming a member, a union passed and returned by value
// between internal functions. A read of bytes never written is `ub` in the
// model (C: unspecified, and the builds disagree: DIVERGENCES.md), so no
// case reads one; Tests/Unions.lean checks it.
#include <stdbool.h>
#include <stdint.h>

typedef union {
  int64_t all;
  struct { uint32_t low; uint32_t high; } s;
} dwords;

typedef union {
  uint64_t all;
  struct { uint32_t low; uint32_t high; } s;
} udwords;

union word {
  uint32_t w;
  int32_t i;
  uint16_t h[2];
  int8_t sb[4];
  uint8_t b[4];
};

struct pair16 { uint16_t a; uint16_t b; };
union pw { struct pair16 p; uint32_t w; };

typedef union {
  __int128 all;
  struct { uint64_t low; int64_t high; } s;
} twords;

static udwords mk(uint32_t lo, uint32_t hi) {
  udwords r;
  r.s.low = lo;
  r.s.high = hi;
  return r;
}

uint64_t join(uint32_t lo, uint32_t hi) {
  udwords r = mk(lo, hi);
  return r.all;
}

int64_t join_signed(uint32_t lo, uint32_t hi) {
  dwords r;
  r.s.high = hi;
  r.s.low = lo;
  return r.all;
}

uint32_t high_word(int64_t x) {
  dwords r;
  r.all = x;
  return r.s.high;
}

uint32_t low_word_init(int64_t x) {
  dwords r = {x};
  return r.s.low;
}

uint64_t init_struct_member(uint32_t lo, uint32_t hi) {
  udwords r = {.s = {lo, hi}};
  return r.all;
}

// A 64-bit multiply from 32-bit halves, the soft-arithmetic way.
uint64_t mul32(uint32_t a, uint32_t b) {
  udwords r;
  uint32_t al = a & 0xFFFFu, ah = a >> 16, bl = b & 0xFFFFu, bh = b >> 16;
  r.s.low = al * bl;
  uint32_t t = r.s.low >> 16;
  r.s.low &= 0xFFFFu;
  t += ah * bl;
  r.s.low += (t & 0xFFFFu) << 16;
  r.s.high = t >> 16;
  t = r.s.low >> 16;
  r.s.low &= 0xFFFFu;
  t += bh * al;
  r.s.low += (t & 0xFFFFu) << 16;
  r.s.high += t >> 16;
  r.s.high += ah * bh;
  return r.all;
}

int64_t negate_dw(int64_t x) {
  dwords r = {x};
  r.s.low = ~r.s.low;
  r.s.high = ~r.s.high;
  r.all += 1;
  return r.all;
}

int32_t as_signed(uint32_t x) {
  union word u;
  u.w = x;
  return u.i;
}

uint32_t halves(uint32_t x, int i) {
  union word u;
  u.w = x;
  if (i < 0 || i > 1) return 0;
  return u.h[i];
}

int32_t signed_byte(uint32_t x, int i) {
  union word u = {x};
  return u.sb[i];
}

uint32_t bump_byte(uint32_t x) {
  union word u;
  u.w = x;
  u.b[0] += 1;
  u.b[3]++;
  u.h[1] ^= 0x0101;
  return u.w;
}

uint32_t from_bytes(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
  union word u = {.b = {a, b, c, d}};
  return u.w;
}

uint32_t from_halves_partial(uint16_t a) {
  union word u = {.h = {a}};
  return u.w;
}

uint32_t pair_word(uint16_t a, uint16_t b) {
  union pw u;
  u.p.a = a;
  u.p.b = b;
  return u.w;
}

uint16_t word_pair(uint32_t w) {
  union pw u = {.w = w};
  return u.p.b;
}

uint64_t i128_high(int64_t hi, uint64_t lo) {
  twords t;
  t.s.low = lo;
  t.s.high = hi;
  return (uint64_t)(t.all >> 64);
}

bool i128_negative(int64_t hi) {
  twords t;
  t.s.low = 0;
  t.s.high = hi;
  return t.all < 0;
}

// A store to one element of the array member `b` keeps the other bytes of
// `b` (the member spans the whole union), so the wider read sees them.
uint32_t element_then_wide(uint32_t x) {
  union word u;
  u.w = x;
  u.b[0] = 1;
  return u.w;
}

uint32_t copied(uint32_t x) {
  union word u, v;
  u.w = x;
  v = u;
  v.b[1] = 0;
  return v.w + (uint32_t)sizeof(union word) + (uint32_t)sizeof(dwords) + (uint32_t)sizeof(twords);
}

uint32_t index_out(uint32_t x, int i) {
  union word u = {x};
  return u.b[i];
}

// lhl-case: join [1,2]
// lhl-case: join [4294967295,4294967295]
// lhl-case: join [0,2147483648]
// lhl-case: join_signed [0,2147483648]
// lhl-case: join_signed [4294967295,4294967295]
// lhl-case: high_word [-1]
// lhl-case: high_word [4294967296]
// lhl-case: high_word [-9223372036854775808]
// lhl-case: low_word_init [-2]
// lhl-case: low_word_init [81985529216486895]
// lhl-case: init_struct_member [3,4]
// lhl-case: mul32 [4294967295,4294967295]
// lhl-case: mul32 [65536,65536]
// lhl-case: mul32 [123456789,987654321]
// lhl-case: negate_dw [5]
// lhl-case: negate_dw [-9223372036854775807]
// lhl-case: negate_dw [-9223372036854775808]
// lhl-case: as_signed [4294967295]
// lhl-case: as_signed [2147483648]
// lhl-case: as_signed [7]
// lhl-case: halves [305419896,0]
// lhl-case: halves [305419896,1]
// lhl-case: halves [305419896,2]
// lhl-case: signed_byte [128,0]
// lhl-case: signed_byte [4278190080,3]
// lhl-case: signed_byte [65280,1]
// lhl-case: bump_byte [255]
// lhl-case: bump_byte [4294967295]
// lhl-case: bump_byte [16909060]
// lhl-case: from_bytes [1,2,3,4]
// lhl-case: from_bytes [255,0,0,128]
// lhl-case: from_halves_partial [43981]
// lhl-case: pair_word [1,2]
// lhl-case: word_pair [305419896]
// lhl-case: i128_high [-1,0]
// lhl-case: i128_high [5,18446744073709551615]
// lhl-case: i128_negative [-1]
// lhl-case: i128_negative [9223372036854775807]
// lhl-case: element_then_wide [305419896]
// lhl-case: copied [4294967295]
// lhl-case: index_out [1,3]
// lhl-case: index_out [1,4]
// lhl-case: index_out [1,-1]
