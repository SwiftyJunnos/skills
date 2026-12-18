// `register` (C17 6.7.1p6) on pointer parameters: a hint with no meaning
// but that the parameter's own address may not be taken. Old calendar
// code declares its pointer parameters so; the pointers keep their mode
// (an in-parameter, an out-parameter, a walked one).
#include <stdint.h>
#include <stdlib.h>

struct ymd { int32_t y, m, d; };

// Both in-parameters, compared field by field.
static int32_t cmp(register const struct ymd *a, register const struct ymd *b) {
  if (a->y != b->y) return a->y < b->y ? -1 : 1;
  if (a->m != b->m) return a->m < b->m ? -1 : 1;
  if (a->d != b->d) return a->d < b->d ? -1 : 1;
  return 0;
}

int32_t compare(struct ymd a, struct ymd b) {
  return cmp(&a, &b);
}

// An out-parameter, written and read through the register pointer.
static void normalize(register struct ymd *t) {
  if (t->m > 12) {
    t->y += (t->m - 1) / 12;
    t->m = (t->m - 1) % 12 + 1;
  }
  if (t->d < 1) abort();
}

struct ymd norm(struct ymd t) {
  normalize(&t);
  return t;
}

// A scalar out-parameter and a register int beside it; passed on.
static void add_to(register int32_t *acc, register int32_t v) {
  *acc += v;
}

static void add_twice(register int32_t *acc, int32_t v) {
  add_to(acc, v);
  add_to(acc, v);
}

int32_t twice(int32_t a, int32_t v) {
  add_twice(&a, v);
  return a;
}

// A walked register pointer: summed within n.
static int32_t sum(register const int32_t *p, register int n) {
  int32_t s = 0;
  for (register int i = 0; i < n; i++) s += p[i];
  return s;
}

int32_t sum4(int32_t a, int32_t b, int32_t c, int32_t d, int n) {
  int32_t v[4] = { a, b, c, d };
  return sum(v, n);
}

// Formerly a rejection program.
static void set(register int *p) { *p = 1; }
int set_one(void) {
  int x = 0;
  set(&x);
  return x;
}

// lhl-case: set_one []
// lhl-case: compare [[2024,1,1],[2024,1,1]]
// lhl-case: compare [[2023,12,31],[2024,1,1]]
// lhl-case: compare [[2024,2,1],[2024,1,9]]
// lhl-case: compare [[2024,1,2],[2024,1,3]]
// lhl-case: norm [[2000,14,3]]
// lhl-case: norm [[2000,12,3]]
// lhl-case: norm [[2000,25,1]]
// lhl-case: norm [[2000,3,0]]
// lhl-case: norm [[2147483647,13,1]]
// lhl-case: twice [1,2]
// lhl-case: twice [2147483647,0]
// lhl-case: twice [1073741824,536870912]
// lhl-case: sum4 [1,2,3,4,4]
// lhl-case: sum4 [1,2,3,4,0]
// lhl-case: sum4 [1,2,3,4,5]
// lhl-case: sum4 [2147483647,1,0,0,2]
