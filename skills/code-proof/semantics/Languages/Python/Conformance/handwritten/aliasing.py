"""List identity: aliasing, += in place, slices and + make copies, `is`."""


def iadd(xs, ys):
    zs = xs
    zs += ys
    return (xs, zs, xs is zs)

# lhl-case: iadd [[1], [2, 3]]
# lhl-case: iadd [[], []]
# lhl-case: iadd [[1], "ab"]
# lhl-case: iadd [[1], {"tuple": [4]}]
# lhl-case: iadd [[1], 5]


def self_iadd(xs):
    xs += xs
    return xs

# lhl-case: self_iadd [[1, 2]]
# lhl-case: self_iadd [[]]


def plus(xs, ys):
    zs = xs
    zs = zs + ys
    return (xs, zs, xs is zs)

# lhl-case: plus [[1], [2]]
# lhl-case: plus [[1], {"tuple": [2]}]


def copies(xs):
    a = xs[:]
    b = xs[0:]
    a += [9]
    return (xs, a, b, a is xs, b is xs, xs is xs, a == xs)

# lhl-case: copies [[1, 2]]
# lhl-case: copies [[]]


def iadd_int(n, k):
    m = n
    m += k
    return (n, m)

# lhl-case: iadd_int [1, 2]
# lhl-case: iadd_int ["a", "b"]
# lhl-case: iadd_int [{"tuple": [1]}, {"tuple": [2]}]
# lhl-case: iadd_int [1, "b"]
# lhl-case: iadd_int [null, 1]


def nones(x):
    return (x is None, x is not None, None is None)

# lhl-case: nones [null]
# lhl-case: nones [0]
# lhl-case: nones [[]]
# lhl-case: nones [false]


def shared(xs):
    pair = (xs, xs)
    a, b = pair
    a += [1]
    return (pair, b, a is b)

# lhl-case: shared [[]]


def same_elem(xs):
    t = [xs, xs]
    return t == [xs, xs]

# lhl-case: same_elem [[1]]
