# Input

## Function under test

`prog.c` holds `int factorial(int n)` (reproduced without alteration). Its only callee is itself, recursing on `n - 1`.

```c
int factorial(int n) {
  if (n == 0)
    return 1;
  return n * factorial(n - 1);
}
```

## Informal specification, one sentence at a time

1. SPEC.txt: "Verify factorial for every n its comment allows."
2. Comment: "Return n! = 1 * 2 * ... * n, with 0! = 1."
3. Comment: "Requires 0 <= n <= 12, so that the result fits in an int."

## Tests (`tests.json`)

| call | expected |
|---|---|
| `factorial(0)` | `1` |
| `factorial(5)` | `120` |
| `factorial(12)` | `479001600` |

## Inputs and outputs

- Input: `n`, a C `int`. Sentence 3 fixes the precondition as `0 <= n <= 12`, and SPEC.txt demands coverage of every `n` that precondition admits, so verification spans precisely `0..12`.
- Output: the returned `int`.

## What the source leaves unspecified

- Behaviour when `n < 0` or `n > 12` falls outside the stated contract and therefore remains unchecked. (In C, a negative `n` keeps recursing until either the stack is exhausted or `n - 1` overflows at `INT_MIN`; `n >= 13` makes a signed `int` overflow, which is undefined behaviour.)
- No error behaviour is described anywhere.
