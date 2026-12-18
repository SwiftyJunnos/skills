// `const struct T *` parameters, read-only (README, "Out-parameters": an
// in-parameter, passed by value): a precomputed divider struct read through
// `d->field` in arithmetic, built by a caller, passed by `&local`, passed on
// to another const-pointer function, beside an out-parameter, and with an
// enum flag field tested with `&`.
#include <stdbool.h>
#include <stdint.h>

enum { DIV_SHIFT_MASK = 0x1F, DIV_POW2 = 0x40, DIV_ADD = 0x80 };

struct div32 { uint32_t magic; uint8_t more; };
struct span { int32_t lo; int32_t hi; int32_t w[4]; };

static inline uint32_t mulhi32(uint32_t a, uint32_t b) {
  return (uint32_t)(((uint64_t)a * b) >> 32);
}

// A divider for d >= 1: a power of two is a shift; otherwise, with
// s = floor(log2 d), M = ceil(2^(33+s) / d) (between 2^32 and 2^33) is
// stored as magic = M - 2^32 and the quotient needs the add-and-halve
// correction (DIV_ADD). 2^(33+s) may not fit 64 bits: from 2^(32+s) = q0*d + r0.
struct div32 div_gen(uint32_t d) {
  int s = 31 - __builtin_clz(d);
  struct div32 r = {0, 0};
  if ((d & (d - 1)) == 0) {
    r.more = (uint8_t)(s | DIV_POW2);
    return r;
  }
  uint64_t p = (uint64_t)1 << (32 + s);
  uint64_t q0 = p / d, r0 = p % d;
  uint64_t m = 2 * q0 + (2 * r0 == 0 ? 0 : 2 * r0 <= d ? 1 : 2);
  r.magic = (uint32_t)m;
  r.more = (uint8_t)(s | DIV_ADD);
  return r;
}

uint32_t div_do(uint32_t n, const struct div32 *d) {
  uint8_t more = d->more;
  if (more & DIV_POW2) return n >> (more & DIV_SHIFT_MASK);
  uint32_t q = mulhi32(d->magic, n);
  uint32_t t = ((n - q) >> 1) + q;
  return t >> (more & DIV_SHIFT_MASK);
}

// Passed on: a const pointer parameter to another const pointer parameter.
uint32_t mod_do(uint32_t n, uint32_t d, const struct div32 *dv) { return n - div_do(n, dv) * d; }

uint32_t divide(uint32_t n, uint32_t d) {
  struct div32 dv = div_gen(d);
  return div_do(n, &dv);
}
uint32_t modulo(uint32_t n, uint32_t d) {
  struct div32 dv = div_gen(d);
  return mod_do(n, d, &dv);
}
// The same divider for several numerators; the struct is never changed.
uint32_t sum_quotients(uint32_t a, uint32_t b, uint32_t d) {
  struct div32 dv = div_gen(d);
  uint32_t s = div_do(a, &dv);
  s += div_do(b, &dv);
  return s + dv.more;
}

// A const struct with an array field, read with an index (undefined outside).
int32_t weight(const struct span *s, int i) { return s->w[i] * (s->hi - s->lo); }
// An out-parameter and an in-parameter of the same struct type.
void clamp_into(struct span *out, const struct span *in) {
  *out = *in;
  if (out->lo > out->hi) out->lo = in->hi;
}
int32_t use_span(int32_t lo, int32_t hi, int i) {
  struct span s = {lo, hi, {1, 2, 3, 4}};
  struct span c = {0, 0, {0}};
  clamp_into(&c, &s);
  int32_t a = weight(&c, i);
  return a + weight(&s, 0);
}
// A field of a local struct passed to a const scalar pointer parameter.
int32_t read_lo(const int32_t *p) { return *p + 1; }
int32_t use_field(int32_t lo) {
  struct span s = {lo, 0, {0}};
  return read_lo(&s.lo);
}

// lhl-case: div_gen [7]
// lhl-case: div_gen [16]
// lhl-case: div_gen [1]
// lhl-case: div_gen [0]
// lhl-case: divide [100,7]
// lhl-case: divide [4294967295,7]
// lhl-case: divide [4294967295,3]
// lhl-case: divide [1000,16]
// lhl-case: divide [5,1]
// lhl-case: divide [4294967295,4294967295]
// lhl-case: divide [123456789,10]
// lhl-case: modulo [100,7]
// lhl-case: modulo [4294967295,10]
// lhl-case: modulo [17,16]
// lhl-case: sum_quotients [70,700,7]
// lhl-case: use_span [1,5,3]
// lhl-case: use_span [9,5,1]
// lhl-case: use_span [1,5,4]
// lhl-case: use_span [-2147483648,2147483647,0]
// lhl-case: use_field [41]
// lhl-case: use_field [2147483647]
