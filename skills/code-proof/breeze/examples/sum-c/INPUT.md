# Input

## Function under test

Located in `sum.c` is `int sum(const int* a, int n)`. It makes no calls.

```c
/* Return the sum of the n elements of a. */
int sum(const int* a, int n) {
  int s = 0;
  for (int i = 0; i <= n; i++)
    s += a[i];
  return s;
}
```

## Informal specification, one sentence at a time

1. Comment: "Return the sum of the n elements of a."

## Tests

The source contains no tests.

## Inputs and outputs

- Input: `a`, pointing to `n` values of type `int` (described as "the n elements of a"), together with `n`, a C `int` giving a length, hence `n >= 0`.
- Output: the `int` value returned.

## What the source leaves unspecified

- Behaviour when the total exceeds the representable `int` range: undocumented; in C signed overflow gives undefined behaviour, therefore it is treated as a fault to check.
- `a == NULL`, or `a` having fewer than `n` entries: not covered by the contract.
- Error behaviour: no documentation exists.
