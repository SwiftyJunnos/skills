// A struct member of a union used as a whole (C17 6.5.2.3p3, 6.2.6.1):
// read as a struct value and assigned from one, through the union's bytes,
// little endian, at the pinned target's struct layout (fields aligned to
// their size, padding between and after them). A store into a struct
// member or a field of one leaves its padding bytes unspecified (6.2.6.1p6,
// modelled as never written, so reading them is `ub`, stricter than C:
// DIVERGENCES.md 10, kept out of this corpus); copying the struct never
// reads them. The
// software floating-point shape: a value type wrapping the bits, converted
// through `union { uint32_t ui; float32_t f; }`.
#include <stdint.h>
#include <stdbool.h>

typedef struct { uint32_t v; } float32_t;
typedef struct { uint64_t v; } float64_t;
typedef struct { uint64_t v64; uint8_t sign; } ext_t;           // 7 bytes of trailing padding
typedef struct { uint8_t tag; uint32_t v; uint16_t w; } mixed_t;  // inner and trailing padding
struct pr { uint32_t a; uint32_t b; };

union ui32_f32 { uint32_t ui; float32_t f; };
union ui64_f64 { uint64_t ui; float64_t f; struct pr halves; };

static float32_t f32_from_bits(uint32_t x) {
  union ui32_f32 uZ;
  uZ.ui = x;
  return uZ.f;
}

static uint32_t f32_to_bits(float32_t a) {
  union ui32_f32 uA;
  uA.f = a;
  return uA.ui;
}

// Negate through the wrapper: flip the sign bit of the bits.
uint32_t f32_neg(uint32_t x) {
  float32_t a = f32_from_bits(x);
  a.v ^= 0x80000000u;
  return f32_to_bits(a);
}

// A float64 split into its halves through a struct member, and back.
uint32_t f64_high(uint64_t x) {
  union ui64_f64 u;
  float64_t f = { x };
  u.f = f;
  struct pr h = u.halves;
  return h.b;
}

uint64_t f64_join(uint32_t lo, uint32_t hi) {
  union ui64_f64 u;
  struct pr h = { lo, hi };
  u.halves = h;
  float64_t f = u.f;
  return f.v;
}

// Formerly a rejection program.
union u3 { uint64_t q; struct pr p; };
uint32_t whole_member(uint64_t a) { union u3 x; x.q = a; struct pr y = x.p; return y.b; }

// Formerly rejection programs: fields after and before padding.
union u1 { uint64_t q; struct { uint8_t tag; uint32_t v; } s; };
uint32_t inner_padding(uint64_t a) { union u1 x; x.q = a; return x.s.v; }
union u2 { uint64_t q; struct { uint32_t v; uint8_t tag; } s; };
uint32_t trailing_padding(uint64_t a) { union u2 x; x.q = a; return x.s.v; }

// A padded struct stored whole and copied back out whole: its padding is
// never read.
union ext_u { ext_t e; uint64_t w[2]; };
uint64_t ext_roundtrip(uint64_t v, uint8_t s) {
  union ext_u u;
  ext_t a = { v, s };
  u.e = a;
  ext_t b = u.e;
  return b.v64 + b.sign + u.w[0];
}

// Inner and trailing padding; fields read back through the integer view.
union mixed_u { mixed_t m; uint8_t b[12]; uint32_t w[3]; };
uint32_t mixed(uint8_t tag, uint32_t v, uint16_t w, int32_t i) {
  union mixed_u u;
  mixed_t a = { tag, v, w };
  u.m = a;
  return i == 0 ? u.b[0] : i == 1 ? u.w[1] : u.b[8] + 256u * u.b[9];
}

// A union initialised from a struct value, and a struct written field by
// field then read whole.
uint64_t init_from_value(uint32_t lo, uint32_t hi) {
  struct pr h = { lo, hi };
  union ui64_f64 u = { .halves = h };
  return u.ui;
}

union pr_first { struct pr p; uint64_t q; };
uint64_t init_first(uint32_t lo, uint32_t hi) {
  struct pr h = { lo, hi };
  union pr_first u = { h };
  return u.q;
}

uint32_t fields_then_whole(uint32_t a, uint32_t b) {
  union ui64_f64 u;
  u.halves.a = a;
  u.halves.b = b;
  struct pr h = u.halves;
  return h.a ^ h.b;
}

// lhl-case: f32_neg [0]
// lhl-case: f32_neg [1065353216]
// lhl-case: f32_neg [3212836864]
// lhl-case: f64_high [4607182418800017408]
// lhl-case: f64_high [18446744073709551615]
// lhl-case: f64_join [0, 1072693248]
// lhl-case: f64_join [4294967295, 2147483648]
// lhl-case: whole_member [81985529216486895]
// lhl-case: whole_member [18446744073709551615]
// lhl-case: inner_padding [81985529216486895]
// lhl-case: trailing_padding [81985529216486895]
// lhl-case: ext_roundtrip [18446744073709551615, 255]
// lhl-case: ext_roundtrip [5, 3]
// lhl-case: mixed [1, 305419896, 4660, 0]
// lhl-case: mixed [1, 305419896, 4660, 1]
// lhl-case: mixed [1, 305419896, 4660, 2]
// lhl-case: init_from_value [1, 2]
// lhl-case: init_from_value [4294967295, 0]
// lhl-case: init_first [3, 4]
// lhl-case: fields_then_whole [255, 65280]
