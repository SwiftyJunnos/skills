"""Unbounded ints print in full: results far beyond CPython's 4300-digit
int-to-str limit (lifted for the oracle, oracle.toml env) agree with Lean's."""


def fact(n):
    r = 1
    i = 2
    while i < n + 1:
        r = r * i
        i = i + 1
    return r


# lhl-case: fact [1600]
# lhl-case: fact [100]


def power(k):
    x = 10
    i = 0
    while i < k:
        x = x * x
        i = i + 1
    return (x, -x, [x - 1])


# lhl-case: power [13]
