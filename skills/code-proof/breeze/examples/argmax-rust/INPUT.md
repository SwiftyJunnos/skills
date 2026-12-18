# Input

## Function under test

`pub fn argmax(xs: &[i32]) -> usize` in `argmax.rs`. Apart from the slice's `len` and indexing, it calls nothing.

```rust
/// Index of the largest element of `xs`, which must not be empty.
pub fn argmax(xs: &[i32]) -> usize {
    let mut best = 0;
    for i in 1..xs.len() {
        if xs[i] > xs[best] {
            best = i;
        }
    }
    best
}
```

## Informal specification, one sentence at a time

1. Doc comment: "Index of the largest element of `xs`, which must not be empty."

## Tests (the `#[test] fn examples`)

| call | expected |
|---|---|
| `argmax(&[3, 9, 2])` | `1` |
| `argmax(&[7])` | `0` |

## Inputs and outputs

- Input: `xs`, a slice of `i32`. By sentence 1, it must contain at least one element.
- Output: the returned `usize`, serving as an index into `xs`.

## What the source leaves unspecified

- If the maximum value appears multiple times, which index comes back (the implementation returns the earliest one).
- Behaviour for an empty slice: excluded from the contract (the implementation returns `0`, which is not a valid index).
- Panics: undocumented; indexing outside the bounds would panic.
