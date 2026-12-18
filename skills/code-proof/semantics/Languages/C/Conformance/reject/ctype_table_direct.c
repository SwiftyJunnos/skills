// expect-reject: pointer dereference of other than a pointer parameter
#include <ctype.h>
int f(int c) { return (*__ctype_b_loc())[c] & 2048; }
