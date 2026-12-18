// expect-reject: reserved name __int_least32_t
#include <stdint.h>
typedef int __int_least32_t;
int f(int a) { return a; }
