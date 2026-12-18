#include <pthread.h>

int counter = 0;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;

static void* worker(void* arg) {
  (void)arg;
  pthread_mutex_lock(&m);
  int t = counter;
  counter = t + 1;
  pthread_mutex_unlock(&m);
  return 0;
}

/* Called once, with counter at 0: run two workers, each incrementing counter
   once under m, and return counter: 2. */
int count_twice(void) {
  pthread_t a, b;
  pthread_create(&a, 0, worker, 0);
  pthread_create(&b, 0, worker, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return counter;
}
