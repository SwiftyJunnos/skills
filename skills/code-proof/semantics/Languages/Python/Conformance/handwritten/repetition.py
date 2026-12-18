"""Sequence repetition at the size limits (64-bit target): counts that do not fit
Py_ssize_t raise OverflowError; results longer than PY_SSIZE_T_MAX raise OverflowError
(str) or MemoryError (list, tuple); empty sequences and counts <= 0 give empty results."""


def rep(xs, n):
    return xs * n

# lhl-case: rep [[1, 2], 9223372036854775808]
# lhl-case: rep [[1, 2], -9223372036854775809]
# lhl-case: rep [[], 9223372036854775808]
# lhl-case: rep [[], 9223372036854775807]
# lhl-case: rep [[1], -9223372036854775808]
# lhl-case: rep [[1, 2], 4611686018427387904]
# lhl-case: rep [[1, 2], 0]
# lhl-case: rep [[1, 2], true]
# lhl-case: rep [[1, 2], false]
# lhl-case: rep ["ab", 4611686018427387904]
# lhl-case: rep ["ab", 18446744073709551616]
# lhl-case: rep ["", 9223372036854775807]
# lhl-case: rep ["ab", -18446744073709551616]
# lhl-case: rep [{"tuple": [1, 2]}, 4611686018427387904]
# lhl-case: rep [{"tuple": []}, 9223372036854775807]
# lhl-case: rep [{"tuple": [1]}, 9223372036854775808]
# lhl-case: rep [[1, 2], 3]
# lhl-case: rep ["ab", 3]


def rep_left(n, xs):
    return n * xs

# lhl-case: rep_left [9223372036854775808, [1]]
# lhl-case: rep_left [4611686018427387904, "ab"]
# lhl-case: rep_left [2, {"tuple": [0]}]


def big_index(xs, i):
    return xs[i]

# lhl-case: big_index [[1, 2], 9223372036854775807]
# lhl-case: big_index [[1, 2], 9223372036854775808]
# lhl-case: big_index [[1, 2], -9223372036854775809]
# lhl-case: big_index ["ab", 18446744073709551616]


def big_slice(xs, a, b):
    return xs[a:b]

# lhl-case: big_slice [[1, 2, 3], -18446744073709551616, 18446744073709551616]
# lhl-case: big_slice ["abc", 9223372036854775808, null]
# lhl-case: big_slice [{"tuple": [1, 2]}, null, -9223372036854775809]
