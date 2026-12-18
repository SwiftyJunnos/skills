/* Sanity run, not a replay: factorial(n) for every n in 0..12 against n!
   computed in 64 bits. Exit 0 when all agree, 1 otherwise. */
#include <stdio.h>
int factorial(int n);
int main(void) {
  long long f = 1;
  for (int n = 0; n <= 12; n++) {
    if (n > 0)
      f *= n;
    if (factorial(n) != f) {
      printf("factorial(%d) = %d, expected %lld\n", n, factorial(n), f);
      return 1;
    }
  }
  printf("all 13 values agree\n");
  return 0;
}
