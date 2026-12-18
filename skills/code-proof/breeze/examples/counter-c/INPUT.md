# Input

## Function under test

`counter.c` defines `int count_twice(void)`, whose `worker` routine runs concurrently on two threads.

```c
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
```

## Informal specification, one sentence at a time

1. Comment: "Run two workers, each incrementing counter once, and return counter: 2."

## Tests

No tests accompany the source.

## Inputs and outputs

- Input: the caller supplies nothing; `counter` gets zeroed prior to execution.
- Output: an `int` value is handed back.

## What the source leaves unspecified

- Ordering guarantees are absent: two threads perform ordinary `int` operations on shared data without synchronisation. Analysis adopts sequential consistency (the `sc` semantics), although C11 likewise classifies this data race as undefined behaviour.

## Semantics

Under `sc`, a pair of threads operate on the common `counter` using no atomic operations; `rc11` would flag the same race (not run here).
