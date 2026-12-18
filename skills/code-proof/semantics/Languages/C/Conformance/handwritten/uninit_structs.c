// Struct locals without an initializer, every scalar member written before
// any read of it: member by member (also of a nested struct), as a whole
// (`v = w;`, `v = make(...)`), on every branch of an if or a switch, a
// struct returned or passed once complete, and a former rejection program.
#include <stdbool.h>
#include <stdint.h>

struct s { int a; };
struct dw { uint32_t low; uint32_t high; };
struct pt { int32_t x; int32_t y; };
struct box { struct pt lo; struct pt hi; bool empty; };

int was_rejected(int n) {
  struct s v;
  v.a = n;
  return v.a;
}

static struct dw split(uint64_t x) {
  struct dw r;
  r.low = (uint32_t)x;
  r.high = (uint32_t)(x >> 32);
  return r;
}

uint64_t join(uint64_t x) {
  struct dw d;
  d = split(x);
  return ((uint64_t)d.high << 32) | d.low;
}

uint32_t high_first(uint32_t lo, uint32_t hi) {
  struct dw d;
  d.high = hi;
  uint32_t h = d.high;
  d.low = lo;
  return h ^ d.low;
}

struct box make_box(int32_t a, int32_t b) {
  struct box bx;
  if (a <= b) {
    bx.lo.x = a;
    bx.hi.x = b;
  } else {
    bx.lo.x = b;
    bx.hi.x = a;
  }
  bx.lo.y = 0;
  bx.hi.y = bx.hi.x - bx.lo.x;
  bx.empty = bx.hi.y == 0;
  return bx;
}

int32_t by_case(int k) {
  struct pt p;
  switch (k) {
    case 0: p.x = 1; p.y = 2; break;
    case 1: p.x = 3; p.y = 4; break;
    default: p.x = -1; p.y = -1;
  }
  return p.x * 10 + p.y;
}

int32_t whole_copy(int32_t a) {
  struct pt q = {a, a + 1};
  struct pt p;
  p = q;
  p.y = p.y * 2;
  return p.x + p.y;
}

int32_t nested_whole(int32_t a) {
  struct box b;
  b.lo.x = a;
  b.lo.y = a;
  b.hi = b.lo;
  b.empty = false;
  return b.hi.x + b.hi.y + b.empty;
}

// lhl-case: was_rejected [5]
// lhl-case: join [0]
// lhl-case: join [18446744073709551615]
// lhl-case: join [4294967296]
// lhl-case: high_first [1,3]
// lhl-case: make_box [3,7]
// lhl-case: make_box [7,3]
// lhl-case: make_box [4,4]
// lhl-case: make_box [-2147483648,2147483647]
// lhl-case: by_case [0]
// lhl-case: by_case [1]
// lhl-case: by_case [9]
// lhl-case: whole_copy [10]
// lhl-case: whole_copy [2147483647]
// lhl-case: nested_whole [-4]
