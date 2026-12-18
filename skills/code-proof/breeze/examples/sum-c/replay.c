/* The witness of Verify.lean, natively: sum([1, 2, 3], 3). The bug is an
   out-of-bounds read, so the exit status 42 comes from valgrind
   (breeze_replay.py); a wrong value would return 42 here. */
#include <stdio.h>
#include <stdlib.h>
int sum(const int* a, int n);
int main(void) {
  int* a = malloc(3 * sizeof *a);
  a[0] = 1;
  a[1] = 2;
  a[2] = 3;
  printf("%d\n", sum(a, 3));
  free(a);
  return 0;
}
