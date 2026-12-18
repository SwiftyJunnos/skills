// expect-reject: library function sqrt
// A library function that may set errno: outside the slice.
#include <errno.h>
#include <math.h>
int f(int x) { errno = 0; (void)sqrt((double)x); return errno; }
