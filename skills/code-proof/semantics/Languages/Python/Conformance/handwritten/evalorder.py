"""Evaluation order: left to right everywhere (ref 6.16), and every argument and
operand is evaluated, observed through which exception escapes first."""


def bin_order(xs, ys):
    return xs[5] + ys[0]

# lhl-case: bin_order [[1], 2]
# lhl-case: bin_order [2, [1]]
# lhl-case: bin_order [[0, 1, 2, 3, 4, 5], 7]


def cmp_order(xs, ys):
    return xs[9] < ys[0]

# lhl-case: cmp_order [[1], 3]
# lhl-case: cmp_order [3, []]


def raise_args(xs):
    raise ValueError(xs[3])

# lhl-case: raise_args [[1]]
# lhl-case: raise_args [[0, 1, 2, 3]]


def aug_order(s, n):
    s += n[0]
    return s

# lhl-case: aug_order [null, 3]
# lhl-case: aug_order [1, [2]]
# lhl-case: aug_order [[1], [[2]]]


def aug_unbound(xs):
    # The target is read before the right side: UnboundLocalError, not IndexError.
    s += xs[5]
    return s

# lhl-case: aug_unbound [[1]]
# lhl-case: aug_unbound [[]]


def call_args(xs, ys):
    return two(xs[4], ys[0])


def two(a, b):
    return (a, b)

# lhl-case: call_args [[1], 3]
# lhl-case: call_args [3, [1]]


def extra_args(n):
    return two(n, n, n)

# lhl-case: extra_args [1]


def few_args(n):
    return two(n)

# lhl-case: few_args [1]


def tuple_order(xs):
    return (xs[0], xs[7])

# lhl-case: tuple_order [[]]
# lhl-case: tuple_order [5]


def bool_is(a, b):
    return (a is b, a is not b, a is True, b is False)

# lhl-case: bool_is [true, true]
# lhl-case: bool_is [true, false]
# lhl-case: bool_is [false, false]
# lhl-case: bool_is [false, true]
