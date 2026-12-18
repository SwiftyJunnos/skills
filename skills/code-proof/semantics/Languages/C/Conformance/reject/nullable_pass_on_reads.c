// expect-reject: may read *rem before writing it
#include <stddef.h>
static void bump(int *r) { *r += 1; }
static int divmod(int a, int *rem) {
  int d;
  if (!rem) rem = &d;
  bump(rem);
  return a;
}
int f(int a) { return divmod(a, NULL); }
