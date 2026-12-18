// expect-reject: address of a static const table element passed to set
#include <stdint.h>
struct ent { uint32_t key; int32_t val; };
static const struct ent TAB[2] = { { 1u, 10 }, { 2u, 20 } };
static void set(const struct ent *e) { ((struct ent *)e)->val = 5; }
int32_t f(int32_t i) { set(&TAB[i]); return TAB[i].val; }
