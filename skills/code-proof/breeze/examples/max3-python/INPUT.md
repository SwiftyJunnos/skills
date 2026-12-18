# Input

## Function under test

The subject is `max3(a: int, b: int, c: int) -> int` from `max3.py`, together with the helper it invokes, `max2(a: int, b: int) -> int`.

```python
def max2(a: int, b: int) -> int:
    return a if a >= b else b


def max3(a: int, b: int, c: int) -> int:
    """Return the largest of a, b and c."""
    return max2(max2(a, b), c)
```

## Informal specification, one sentence at a time

1. The `max3` docstring declares: "Return the largest of a, b and c."

No docstring accompanies `max2`.

## Tests (the module's `assert`s)

| call | expected |
|---|---|
| `max3(1, 5, 3)` | `5` |
| `max3(-2, -7, -2)` | `-2` |

## Inputs and outputs

- Every input among `a`, `b`, `c` is a Python `int` with no bound.
- The result is an `int` produced by the return statement.

## What the source leaves unspecified

- Non-`int` arguments: an `int` annotation exists, yet nothing validates it at runtime, and verification covers only `int` arguments.
- Tie-breaking: whichever tied argument comes back makes no observable difference, because ties carry identical values.
- Failure behaviour: nothing documents it.
