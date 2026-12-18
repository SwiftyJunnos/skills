# Input

## Function under test

`withdraw.c` provides `int two_withdrawals(void)`; its `worker` executes on two threads, each holding mutex `m` across both the check and the subtraction.

```c
int balance;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;

static void* worker(void* arg) {
  (void)arg;
  pthread_mutex_lock(&m);
  if (balance >= 60) {
    balance -= 60;
  }
  pthread_mutex_unlock(&m);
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
```

## Informal specification, one sentence at a time

1. "Start with 100 in the account" — `two_withdrawals` sets `balance` itself; nothing is assumed about its entry value.
2. "let two workers each withdraw 60 if the balance covers it" — describes the workers.
3. "and return the balance: never negative (no overdraft)." — gives the required result: `two_withdrawals() >= 0`.

## Tests

No tests accompany the source.

## Semantics

Modelling uses `sc`: a pair of threads share `balance`, with access serialised by a mutex; pthread mutexes are sequentially consistent for the accesses they guard.
