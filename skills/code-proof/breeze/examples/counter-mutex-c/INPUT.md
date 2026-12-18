# Input

## Function under test

`counter.c` provides `int count_twice(void)`; its `worker` executes on two threads, with each thread's increment enclosed by mutex `m`.

```c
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
int count_twice(void) { /* create both, join both */ return counter; }
```

## Informal specification, one sentence at a time

1. "Called once, with counter at 0" — states the entry assumption.
2. "run two workers, each incrementing counter once under m, and return counter: 2." — gives the required result.

## Tests

No tests accompany the source.

## Semantics

Modelling uses `sc`: a pair of threads share `counter`, with access serialised by a mutex; pthread mutexes are sequentially consistent for the accesses they guard.
