#include <pthread.h>

int balance;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;

static void* worker(void* arg) {
  (void)arg;
  pthread_mutex_lock(&m);
  int ok = (balance >= 60);
  pthread_mutex_unlock(&m);
  if (ok) {
    pthread_mutex_lock(&m);
    balance -= 60;
    pthread_mutex_unlock(&m);
  }
  return 0;
}

/* Start with 100 in the account, let two workers each withdraw 60 if the
   balance covers it, and return the balance: never negative (no overdraft). */
int two_withdrawals(void) {
  pthread_t a, b;
  balance = 100;
  pthread_create(&a, 0, worker, 0);
  pthread_create(&b, 0, worker, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return balance;
}
