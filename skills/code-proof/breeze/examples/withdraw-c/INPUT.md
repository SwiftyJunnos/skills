# Input

## Function under test

`withdraw.c` defines `int two_withdrawals(void)`, whose `worker` routine runs concurrently on two threads. Every access to `balance` while the workers run holds mutex `m`, but the check and the subtraction sit in two separate critical sections.

```c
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
```

## Informal specification, one sentence at a time

1. "Start with 100 in the account" — `two_withdrawals` sets `balance` itself; nothing is assumed about its entry value.
2. "let two workers each withdraw 60 if the balance covers it" — describes the workers.
3. "and return the balance: never negative (no overdraft)." — gives the required result: `two_withdrawals() >= 0`.

## Tests

No tests accompany the source.

## Inputs and outputs

- Input: the caller supplies nothing; `balance` is set to `100` first, and `m` starts unlocked (`PTHREAD_MUTEX_INITIALIZER`).
- Output: an `int` value is handed back.

## Semantics

Modelling uses `sc`: a pair of threads share `balance`, every access serialised by a mutex, so the program has no data race and its C11 executions are the SC interleavings of its critical sections. The question is atomicity, not ordering: whether two critical sections act as one.
