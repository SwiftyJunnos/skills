// expect-reject: struct member of a union with a field of type bool
#include <stdint.h>
#include <stdbool.h>
uint32_t f(uint64_t a) {
  union { uint64_t q; struct { uint32_t v; bool neg; } s; } x;
  x.q = a;
  return x.s.v;
}
