// expect-reject: ++ or -- of a union member inside an expression
#include <stdint.h>
union u { int32_t i; uint32_t w; };
int f(int a) { union u v; v.i = a; int r = v.i++ * 2; return r + v.i; }
