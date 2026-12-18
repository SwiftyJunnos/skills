// typedef at file scope: names for integer types (also through a header's
// typedef name), _Bool and structs, chained; a typedef and the struct it
// names declared in either order.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef int myint;
typedef unsigned int word;
typedef word index_t;
typedef bool flag;
typedef struct pair pair;
struct pair { int32_t a; uint8_t b; };
typedef struct span { size_t lo; size_t hi; } span;

word wsum(word a, index_t b) { return a + b; }
flag nonzero(word a) { return a; }
pair mkpair(int32_t a, uint8_t b) {
  pair p = {a, b};
  return p;
}
int32_t pair_sum(pair p) { return p.a + p.b; }
size_t span_len(span s) { return s.hi - s.lo; }

// Formerly a rejection program (typedef rejected).
myint same_myint(myint a) { return a; }

// lhl-case: wsum [4294967295,2]
// lhl-case: nonzero [0]
// lhl-case: nonzero [7]
// lhl-case: mkpair [-5,255]
// lhl-case: pair_sum [[2147483647,0]]
// lhl-case: pair_sum [[2147483647,1]]
// lhl-case: span_len [[3,10]]
// lhl-case: span_len [[10,3]]
// lhl-case: same_myint [-2147483648]
