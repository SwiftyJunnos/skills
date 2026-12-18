// The address of a static const table element passed to a `const T *`
// in-parameter (`f(&TABLE[i])`): the object is const, so the callee only
// reads it, and the element is passed by value. A struct table looked up by
// index, a 2-D table, a field of an element, a block-scope table, the
// index computed, an index outside the table (ub, as is any such access).
// An index of exactly the length (`&TAB[4]`, one past the end: a valid
// address, its read in the callee undefined) is ub in the model too, but the
// oracle cannot decide it: only AddressSanitizer sees the read, as a global
// buffer overflow, which the harness does not take as evidence of undefined
// behaviour; such cases are left out.
#include <stdint.h>
#include <stdbool.h>

struct ent { uint32_t key; int32_t val; };
struct pair { struct ent lo, hi; };

static const struct ent TAB[4] = { { 1u, 10 }, { 2u, -20 }, { 3u, 30 }, { 0xffffffffu, 2147483647 } };
static const uint16_t SQ[2][3] = { { 1, 4, 9 }, { 16, 25, 36 } };
static const struct pair PAIRS[2] = { { { 1u, 2 }, { 3u, 4 } }, { { 5u, 6 }, { 7u, 8 } } };

static int64_t weigh(const struct ent *e) { return (int64_t)e->key * 2 + e->val; }
static uint32_t get16(const uint16_t *p) { return *p; }
static int32_t sum_val(const struct ent *e) { return e->val + 1; }
static bool same(const struct ent *a, const struct ent *b) { return a->key == b->key && a->val == b->val; }

int64_t look(int32_t i) { return weigh(&TAB[i]); }

uint32_t square(int32_t i, int32_t j) { return get16(&SQ[i][j]); }

int32_t pair_hi(int32_t i) { return sum_val(&PAIRS[i].hi); }

int32_t overflow_val(int32_t i) { return sum_val(&TAB[i]); }

bool compare(int32_t i, int32_t j) { return same(&TAB[i], &TAB[j]); }

int64_t scan(uint32_t key) {
  for (int32_t i = 0; i < 4; i++)
    if (TAB[i].key == key) return weigh(&TAB[i]);
  return -1;
}

int64_t local_table(int32_t i) {
  static const struct ent LOCAL[2] = { { 9u, 9 }, { 8u, -8 } };
  return weigh(&LOCAL[i & 1]);
}

// lhl-case: look [0]
// lhl-case: look [1]
// lhl-case: look [3]
// lhl-case: look [-1]
// lhl-case: square [0, 2]
// lhl-case: square [1, 1]
// lhl-case: square [2, 0]
// lhl-case: pair_hi [0]
// lhl-case: pair_hi [1]
// lhl-case: overflow_val [3]
// lhl-case: overflow_val [2]
// lhl-case: compare [1, 1]
// lhl-case: compare [1, 2]
// lhl-case: scan [3]
// lhl-case: scan [7]
// lhl-case: local_table [0]
// lhl-case: local_table [5]
