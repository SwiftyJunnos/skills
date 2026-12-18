"""Call frames: a callee starts with only its parameters bound; the caller's locals are back after."""


def caller(x):
    y = x + 1
    r = callee(x)
    return (x, y, r)


def callee(a):
    if a > 0:
        b = 1
    return b

# lhl-case: caller [5]
# lhl-case: caller [0]


def keeps(x):
    y = 10
    z = clobber(x)
    return (x, y, z)


def clobber(p):
    q = p * 2
    p = 0
    return q

# lhl-case: keeps [4]


def only_aug(n):
    s += n
    return s

# lhl-case: only_aug [1]
