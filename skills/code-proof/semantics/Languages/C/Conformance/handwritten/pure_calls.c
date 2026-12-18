// Calls of loop-free functions without pointers, globals or abort (`ub_only`) as
// operands of one operator: C leaves their order unspecified, and it cannot
// change the outcome (README "Pure calls"). CMSIS-NN's softmax helpers nest them:
// `dhm(divide(dhm(x2, x2), 2) + dhm(x2, x), 715827883)`.
#include <stdint.h>

static int32_t dbl(int32_t a) { return a * 2; }
static int32_t half(int32_t a) { if (a < 0) { return -((-a) / 2); } return a / 2; }
static int32_t clz1(uint32_t v) { if (v == 0U) { return 32; } return __builtin_clz(v); }
static int32_t mix(int32_t a, int32_t b) { return dbl(a) - half(b) + clz1((uint32_t)a); }

int sum2(int a, int b) { return dbl(a) + half(b); }
int nest(int a, int b) { return mix(dbl(a) + half(b), half(a) - dbl(b)) * mix(b, a); }
int cmp(int a, int b) { return dbl(a) < half(b) ? clz1((uint32_t)b) : clz1((uint32_t)a) + dbl(b); }

// lhl-case: sum2 [3,9]
// lhl-case: sum2 [-5,-9]
// lhl-case: sum2 [1073741824,2]
// lhl-case: sum2 [2,1073741824]
// lhl-case: nest [7,3]
// lhl-case: nest [-100,40]
// lhl-case: nest [1073741824,1]
// lhl-case: cmp [1,100]
// lhl-case: cmp [100,1]
// lhl-case: cmp [0,0]
// lhl-case: cmp [1073741824,0]
