"""Control flow: if/else, while, break, continue, return, truthiness, and/or, ifexp."""


def count(n):
    i, s = 0, 0
    while i < n:
        i += 1
        if i == 3:
            continue
        if i > 7:
            break
        s += i
    return (i, s)

# lhl-case: count [0]
# lhl-case: count [3]
# lhl-case: count [5]
# lhl-case: count [100]
# lhl-case: count [-2]


def truth(x):
    if x:
        r = 1
    else:
        r = 0
    return (r, not x, x and 5, x or 6, 7 if x else 8)

# lhl-case: truth [0]
# lhl-case: truth [1]
# lhl-case: truth [-1]
# lhl-case: truth [null]
# lhl-case: truth [""]
# lhl-case: truth ["a"]
# lhl-case: truth [[]]
# lhl-case: truth [[0]]
# lhl-case: truth [{"tuple": []}]
# lhl-case: truth [{"tuple": [null]}]
# lhl-case: truth [true]
# lhl-case: truth [false]


def noret(x):
    x = x + 1

# lhl-case: noret [1]


def early(x):
    if x < 0:
        return
    while True:
        return x * 2
    return 99

# lhl-case: early [-1]
# lhl-case: early [21]


def unbound(x):
    if x:
        y = 1
    return y

# lhl-case: unbound [1]
# lhl-case: unbound [0]


def raises(k):
    if k == 0:
        raise ValueError("v")
    if k == 1:
        raise TypeError
    if k == 2:
        raise IndexError("i", 1)
    return k

# lhl-case: raises [0]
# lhl-case: raises [1]
# lhl-case: raises [2]
# lhl-case: raises [3]


def calls(n):
    return helper(n, n + 1) + helper(1, 2)


def helper(a, b):
    return a * b

# lhl-case: calls [3]
# lhl-case: calls [-4]


def arity(n):
    return helper(n)

# lhl-case: arity [1]


def recurse(n):
    if n <= 0:
        return 0
    return n + recurse(n - 1)

# lhl-case: recurse [0]
# lhl-case: recurse [10]
# lhl-case: recurse [200]
