// expect-reject: which may not read *e before anything else
#include <stdint.h>
struct ent { uint32_t key; int32_t val; };
static const struct ent TAB[2] = { { 1u, 10 }, { 2u, 20 } };
static int32_t val(const struct ent *e, int32_t skip) {
  if (skip) return 0;
  return e->val;
}
int32_t f(int32_t i, int32_t s) { return val(&TAB[i], s); }
