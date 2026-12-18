"""Equality across types: == and != never raise in the slice; different types are unequal."""


def eq(a, b):
    return (a == b, a != b, b == a)

# lhl-case: eq [[1], {"tuple": [1]}]
# lhl-case: eq [[], {"tuple": []}]
# lhl-case: eq ["a", ["a"]]
# lhl-case: eq [null, 0]
# lhl-case: eq [null, false]
# lhl-case: eq [0, false]
# lhl-case: eq [1, true]
# lhl-case: eq [2, true]
# lhl-case: eq ["", []]
# lhl-case: eq [[1, [2, {"tuple": [3]}]], [1, [2, {"tuple": [3]}]]]
# lhl-case: eq [[1, [2, {"tuple": [3]}]], [1, [2, [3]]]]
# lhl-case: eq [{"tuple": [1, 2]}, {"tuple": [1, 2, 3]}]
# lhl-case: eq [[true], [1]]
# lhl-case: eq ["ab", "ab"]
# lhl-case: eq [12345678901234567890123, 12345678901234567890123]
