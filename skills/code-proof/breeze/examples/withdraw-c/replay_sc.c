/* The witness of Verify_sc.lean, natively: two_withdrawals(), unchanged, in a
   stress loop. Every access to balance is under m, so ThreadSanitizer has no
   data race to report: the overdraft shows only when both workers' checks run
   before either subtraction. On its own the gap between a worker's unlock and
   its relock is a few instructions, and the loop hits it about once in 10^5
   calls; a contender thread that holds m for about a microsecond at a time
   makes a worker block at its second lock while the other passes its check.
   The contender only takes and releases m: it adds waiting, never a new step
   of the workers. Exit 42 on the first negative balance, 0 if none shows. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>

extern pthread_mutex_t m;
int two_withdrawals(void);

static atomic_int stop;

static void* contend(void* arg) {
  (void)arg;
  while (!atomic_load(&stop)) {
    pthread_mutex_lock(&m);
    for (volatile int k = 0; k < 1000; k++) {
    }
    pthread_mutex_unlock(&m);
  }
  return 0;
}

int main(void) {
  pthread_t c;
  pthread_create(&c, 0, contend, 0);
  int i, r = 0;
  for (i = 1; i <= 50000 && r >= 0; i++) {
    r = two_withdrawals();
  }
  atomic_store(&stop, 1);
  pthread_join(c, 0);
  if (r < 0) {
    printf("iteration %d: balance %d\n", i - 1, r);
    return 42;
  }
  printf("50000 iterations: no overdraft\n");
  return 0;
}
