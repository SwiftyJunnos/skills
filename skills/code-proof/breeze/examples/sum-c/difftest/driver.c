/* Native driver for the native-run check: one case per run. argv holds the
   elements of `a`; `a` is a malloc'd array of exactly that many ints, as the
   contract says. Prints `[elements] => result`. Where the source faults (a
   sanitizer, `-ftrapv`), the process dies and run.sh prints FAULT. */
#include <stdio.h>
#include <stdlib.h>
int sum(const int* a, int n);
int main(int argc, char** argv) {
  int n = argc - 1;
  int* a = malloc(n * sizeof *a);
  for (int i = 0; i < n; i++)
    a[i] = (int)atol(argv[i + 1]);
  printf("[");
  for (int i = 0; i < n; i++)
    printf(i ? " %d" : "%d", a[i]);
  printf("] => ");
  fflush(stdout);
  int r = sum(a, n);
  printf("%d\n", r);
  free(a);
  return 0;
}
