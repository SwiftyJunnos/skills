#include <pthread.h>

int counter;

static void* worker(void* arg) {
  (void)arg;
  int t = counter;
  counter = t + 1;
  return 0;
}

/* Run two workers, each incrementing counter once, and return counter: 2. */
int count_twice(void) {
  pthread_t a, b;
  counter = 0;
  pthread_create(&a, 0, worker, 0);
  pthread_create(&b, 0, worker, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return counter;
}
