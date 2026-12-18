// expect-reject: the same object passed twice
// The loop counter is a file-scope object: a callee in the body sets it
// back, so one iteration index is used twice, the second time reading an
// element already written through out (C reads the new value; a copy-in
// would read the old one).
#include <stdint.h>
struct row { int32_t v[4]; };
static int i;
static int once;
static void rewind_once(void) {
  if (i == 1 && !once) { once = 1; i = -1; }
}
static void bump(const struct row *src, struct row *dst) {
  for (i = 0; i < 4; i++) { dst->v[i] = src->v[i] + 1; rewind_once(); }
}
int32_t h(int32_t x) {
  struct row r = { { x, 10, 20, 30 } };
  i = 0;
  once = 0;
  bump(&r, &r);
  return r.v[0] * 1000 + r.v[1];
}
// lhl-case: h [1]
