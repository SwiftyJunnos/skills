"""Call depth: the called function is depth 1, and a call at depth 901 raises
RecursionError (the oracle fixes CPython's limit so, oracle.py CALL_DEPTH). down(n)
makes n + 1 nested calls."""


def down(n):
    if n == 0:
        return 0
    return down(n - 1) + 1

# lhl-case: down [0]
# lhl-case: down [10]
# lhl-case: down [898]
# lhl-case: down [899]
# lhl-case: down [900]
# lhl-case: down [2000]


def mutual_a(n):
    if n <= 0:
        return 0
    return mutual_b(n - 1) + 1


def mutual_b(n):
    if n <= 0:
        return 0
    return mutual_a(n - 1) + 1

# lhl-case: mutual_a [899]
# lhl-case: mutual_a [900]


def depth_restored(n):
    r = down(n)
    s = down(n)
    return (r, s)

# lhl-case: depth_restored [898]
# lhl-case: depth_restored [899]
