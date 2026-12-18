// sizeof (C17 6.5.3.4): of a type name or of an expression (not evaluated),
// an integer constant of type size_t; sizes and padding are the pinned
// target's (x86-64 LP64).
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct pad { signed char c; int i; short s; };
struct wide { int8_t a; int64_t b; bool f; };
struct big { __int128 q; uint8_t t; };
struct nest { struct pad p[3]; uint16_t u; };
typedef struct wide wide_t;
static const uint32_t table[5] = {1, 2, 3, 4, 5};

size_t s_scalars(void) {
  return sizeof(signed char) * 1 + sizeof(short) * 10 + sizeof(int) * 100 + sizeof(long) * 1000
         + sizeof(long long) * 10000 + sizeof(_Bool) * 100000 + sizeof(unsigned __int128) * 1000000;
}
size_t s_structs(void) {
  return sizeof(struct pad) + 100 * sizeof(wide_t) + 10000 * sizeof(struct big)
         + 1000000 * sizeof(struct nest);
}
size_t s_arrays(void) {
  int32_t a[7] = {0};
  struct pad ps[2] = {{0}};
  return sizeof a + 1000 * sizeof ps + 100000 * sizeof(uint16_t[9]) + 10000000 * sizeof table;
}
size_t s_exprs(int x, struct wide w) {
  int64_t a[3] = {0};
  return sizeof x + 10 * sizeof(x + 1L) + 100 * sizeof w.f + 1000 * sizeof(a[2])
         + 10000 * sizeof(x == 1) + 100000 * sizeof(w) + 1000000 * sizeof(a[x]);
}
// The operand is not evaluated: no overflow, no index outside the array.
int not_evaluated(int x) {
  int a[2] = {0};
  return (int)sizeof(x * 2147483647) + (int)sizeof(a[x]) + (int)sizeof(x / 0);
}
// sizeof in arithmetic: the usual arithmetic conversions to size_t.
int normalize(unsigned long x) {
  int lz = 0;
  while (lz < 64 && !(x >> (63 - lz) & 1)) lz++;
  return lz - (int)(8 * sizeof(long) - 32);
}
long elems(void) {
  int32_t a[11] = {0};
  return (long)(sizeof a / sizeof a[0]);
}
int below(int i) { return i - sizeof(int); }
size_t wrap(void) { return 0 - sizeof(short); }
// A sizeof in a constant initializer and an array length.
static const size_t sz = sizeof(struct nest) * 2;
size_t const_init(void) {
  uint8_t buf[sizeof(struct pad)] = {0};
  return sz + sizeof buf;
}

// Formerly a rejection program (sizeof rejected).
int f(int a) {
  return (int)sizeof(a);
}

// lhl-case: s_scalars []
// lhl-case: s_structs []
// lhl-case: s_arrays []
// lhl-case: s_exprs [1,[0,0,false]]
// lhl-case: not_evaluated [5]
// lhl-case: normalize [1]
// lhl-case: normalize [0]
// lhl-case: normalize [18446744073709551615]
// lhl-case: elems []
// lhl-case: below [3]
// lhl-case: below [-2147483648]
// lhl-case: wrap []
// lhl-case: const_init []
// lhl-case: f [0]
