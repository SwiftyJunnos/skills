"""Integers: unbounded + - *, unary, comparisons, bool as int."""


def arith(a, b):
    return (a + b, a - b, a * b, -a, +b, a * b * b * a)

# lhl-case: arith [0, 0]
# lhl-case: arith [3, -7]
# lhl-case: arith [9223372036854775807, 1]
# lhl-case: arith [-9223372036854775808, -1]
# lhl-case: arith [123456789012345678901234567890, 987654321098765432109876543210]
# lhl-case: arith [true, false]
# lhl-case: arith [true, 5]
# lhl-case: arith ["a", 1]
# lhl-case: arith [null, 1]


def cmps(a, b):
    return (a < b, a <= b, a > b, a >= b, a == b, a != b)

# lhl-case: cmps [1, 2]
# lhl-case: cmps [2, 2]
# lhl-case: cmps [-3, -4]
# lhl-case: cmps [true, 1]
# lhl-case: cmps [false, -1]
# lhl-case: cmps [1, "1"]
# lhl-case: cmps [null, null]
# lhl-case: cmps [null, 0]
