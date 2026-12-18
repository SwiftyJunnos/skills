// expect-reject: pointer dereference of other than a pointer parameter
#include <ctype.h>
int f(int c) { return isalpha(c); }
