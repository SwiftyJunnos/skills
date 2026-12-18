// expect-reject: of plain int
#include <stdint.h>
struct s { int32_t a : 3; };
int f(int a) { struct s v = {0}; v.a = a; return v.a; }
