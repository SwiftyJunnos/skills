/* The witness of Verify_sc.lean, natively: count_twice(), whose workers race on
   counter. ThreadSanitizer reports the race and exits 42 (breeze_replay.py sets
   TSAN_OPTIONS); a lost update observed without it also returns 42 here. */
#include <stdio.h>
int count_twice(void);
int main(void) {
  int r = count_twice();
  printf("%d\n", r);
  return r == 2 ? 0 : 42;
}
