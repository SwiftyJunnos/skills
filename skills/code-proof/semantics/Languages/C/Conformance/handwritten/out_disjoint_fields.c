// Out-arguments that designate disjoint fields of one object: `f(&v.x, &v.y)` and
// `f(&p->a, &p->b)` (timelib's `do_range_limit(0, 60, 60, &rt->s, &rt->i)`): the two
// pointers do not overlap, so copy-in/copy-out of each is C's meaning. Nested fields
// (`&v.in.lo`, `&v.in.hi`, `&v.top`) likewise; a field and its enclosing struct, the
// same field twice, or an array element stay rejected (reject/out_*_overlap*.c).
#include <stdint.h>

struct s { int x; int y; };
struct pair { int64_t lo; int64_t hi; };
struct t { int64_t top; struct pair in; int64_t tail; };

void both(int *p, int *q) { *p = *q + 1; *q = 2; }

int f(int a) {
  struct s v = {a, a};
  both(&v.x, &v.y);
  return v.x + 10 * v.y;
}

// The carry of a value into the next field (timelib's do_range_limit shape).
static void carry(int64_t lim, int64_t *a, int64_t *b) {
  if (*a >= lim) { *b += *a / lim; *a -= lim * (*a / lim); }
  if (*a < 0) { *b -= 1; *a += lim; }
}

static void norm(struct t *p) {
  carry(60, &p->in.lo, &p->in.hi);
  carry(60, &p->in.hi, &p->top);
  carry(24, &p->top, &p->tail);
}

int64_t g(int64_t lo, int64_t hi, int64_t top) {
  struct t v = {top, {lo, hi}, 0};
  norm(&v);
  return v.in.lo + 100 * v.in.hi + 10000 * v.top + 1000000 * v.tail;
}

// The callee writes the second before reading the first: each is its own object.
static void cross(int *p, int *q) { *q = 7; *p = *p + *q; }

int h(int a) {
  struct s v = {a, 0};
  cross(&v.x, &v.y);
  cross(&v.y, &v.x);
  return v.x * 1000 + v.y;
}

// lhl-case: f [3]
// lhl-case: f [-1]
// lhl-case: f [2147483647]
// lhl-case: g [59,59,23]
// lhl-case: g [61,0,0]
// lhl-case: g [3600,0,0]
// lhl-case: g [-1,0,0]
// lhl-case: g [0,0,48]
// lhl-case: g [9223372036854775807,0,0]
// lhl-case: g [0,0,9223372036854775807]
// lhl-case: h [5]
// lhl-case: h [-7]
