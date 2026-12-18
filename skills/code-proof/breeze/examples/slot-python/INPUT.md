# Input

## Function under test

The routine under examination is `slot(name: str) -> int` in `slot.py`. It consults the module-level `TABLE` and invokes the builtins `hash` and `abs`.

```python
TABLE = [3, 1, 4, 1, 5, 9, 2, 6]


def slot(name: str) -> int:
    """Return the TABLE entry that name hashes to."""
    return TABLE[abs(hash(name)) % 10]
```

## Informal specification, one sentence at a time

1. Docstring: "Return the TABLE entry that name hashes to."

## Tests

The source ships no tests.

## Inputs and outputs

- Input: `name` of type `str`, influencing execution solely through `hash(name)`.
- Output: the `int` that is returned, described by sentence 1 as an entry of `TABLE`.
- State: `TABLE`, an 8-element list initialised at import time.

## What the source leaves unspecified

- The choice of entry for any particular name: "hashes to" identifies no hash function, and `hash` over `str` is randomised per process (`PYTHONHASHSEED`).
- Whether `slot` can raise: this is undocumented, and a lookup expected to yield an entry is therefore treated as non-raising.
