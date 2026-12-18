"""Function names outside the Basic Multilingual Plane: the generated lookup
theorems must spell them as Lean string literals (lean_module.lean_str), not
JSON surrogate escapes, or `rfl` fails to elaborate."""


def 𐐀():
    return 7


def café(x):
    return x + 1


def f():
    return 𐐀() + café(1)


# lhl-case: f []
# lhl-case: café [41]
