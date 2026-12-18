// A pointer parameter that is itself const (`T *const p`, `const T *const
// p`): the qualifier belongs to the parameter object (C17 6.7.3), which
// clang never lets the function assign; the pointee rules are those of
// `T *p` and `const T *p` (copy-in/copy-out, by value).
#include <stdint.h>
#include <stdbool.h>

struct div32 { uint32_t magic; uint8_t more; };
struct acc { int32_t sum; int32_t n; };

// Formerly rejection programs.
static void set(int *const p) { *p = 1; }
int out_const_pointer(int a) { set(&a); return a; }

static unsigned get(const struct div32 *const d) { return d->magic; }
unsigned const_struct_const_pointer(unsigned m) {
  struct div32 d = { m, 0 };
  return get(&d);
}

static void add(struct acc *const a, const int32_t *const v) {
  a->sum += *v;
  a->n++;
}

// Passed on from a const pointer to a plain one and back.
static void add_twice(struct acc *const a, const int32_t *v) {
  add(a, v);
  add(a, v);
}

static bool div_ok(const struct div32 *const d, uint32_t x, uint32_t *const q) {
  if (d->magic == 0) return false;
  *q = x / d->magic + d->more;
  return true;
}

int32_t mean3(int32_t x, int32_t y, int32_t z) {
  struct acc a = { 0, 0 };
  add(&a, &x);
  add(&a, &y);
  add_twice(&a, &z);
  return a.sum / a.n;
}

uint32_t divide(uint32_t m, uint32_t x) {
  struct div32 d = { m, 1 };
  uint32_t q = 7;
  if (!div_ok(&d, x, &q)) return q;
  return q;
}

// lhl-case: out_const_pointer [5]
// lhl-case: const_struct_const_pointer [9]
// lhl-case: mean3 [1,2,3]
// lhl-case: mean3 [-8,0,4]
// lhl-case: mean3 [2147483647,1,0]
// lhl-case: divide [3,10]
// lhl-case: divide [0,10]
// lhl-case: divide [4294967295,4294967295]
