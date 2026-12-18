// expect-reject: union member of type union
#include <stdint.h>
union in { uint32_t w; uint16_t h[2]; };
union out { uint64_t q; union in i; };
int f(int a) { return a; }
