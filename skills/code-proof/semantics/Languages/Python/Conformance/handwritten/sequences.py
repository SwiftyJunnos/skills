"""Lists, tuples, strings: indexing, slicing, len, min, +, *, ==, <, unpacking."""


def idx(xs, i):
    return xs[i]

# lhl-case: idx [[10, 20, 30], 0]
# lhl-case: idx [[10, 20, 30], 2]
# lhl-case: idx [[10, 20, 30], 3]
# lhl-case: idx [[10, 20, 30], -1]
# lhl-case: idx [[10, 20, 30], -3]
# lhl-case: idx [[10, 20, 30], -4]
# lhl-case: idx [[], 0]
# lhl-case: idx [[10, 20], true]
# lhl-case: idx [[10, 20], null]
# lhl-case: idx [[10, 20], "0"]
# lhl-case: idx [{"tuple": [1, 2]}, 1]
# lhl-case: idx ["abc", 1]
# lhl-case: idx ["abc", -1]
# lhl-case: idx ["abc", 5]
# lhl-case: idx [5, 0]
# lhl-case: idx [null, 0]


def sl(xs, a, b):
    return (xs[a:b], xs[a:], xs[:b], xs[:], len(xs[a:b]))

# lhl-case: sl [[0, 1, 2, 3, 4], 1, 3]
# lhl-case: sl [[0, 1, 2, 3, 4], 3, 1]
# lhl-case: sl [[0, 1, 2, 3, 4], 0, 99]
# lhl-case: sl [[0, 1, 2, 3, 4], 99, 100]
# lhl-case: sl [[0, 1, 2, 3, 4], -2, -1]
# lhl-case: sl [[0, 1, 2, 3, 4], -99, 2]
# lhl-case: sl [[0, 1, 2, 3, 4], -1, -99]
# lhl-case: sl [[0, 1, 2, 3, 4], null, null]
# lhl-case: sl [[0, 1, 2, 3, 4], true, 3]
# lhl-case: sl [[], 0, 0]
# lhl-case: sl [[], -1, 1]
# lhl-case: sl ["hello", 1, 4]
# lhl-case: sl ["hello", -3, 99]
# lhl-case: sl [{"tuple": [1, 2, 3]}, 1, 2]
# lhl-case: sl [[0, 1, 2], "a", 1]
# lhl-case: sl [[0, 1, 2], 0, "b"]
# lhl-case: sl [7, 0, 1]


def ln(x):
    return len(x)

# lhl-case: ln [[]]
# lhl-case: ln [[1, [2, 3]]]
# lhl-case: ln [""]
# lhl-case: ln ["héllo"]
# lhl-case: ln [{"tuple": [1, 2, 3]}]
# lhl-case: ln [3]
# lhl-case: ln [null]


def mn2(a, b):
    return min(a, b)

# lhl-case: mn2 [1, 2]
# lhl-case: mn2 [2, 1]
# lhl-case: mn2 [2, 2]
# lhl-case: mn2 [-5, true]
# lhl-case: mn2 [true, 1]
# lhl-case: mn2 [1, true]
# lhl-case: mn2 ["b", "a"]
# lhl-case: mn2 [[1, 2], [1]]
# lhl-case: mn2 [1, "a"]
# lhl-case: mn2 [null, 1]


def mn3(a, b, c):
    return min(a, b, c)

# lhl-case: mn3 [3, 1, 2]
# lhl-case: mn3 [1, 1, 0]
# lhl-case: mn3 [5, 4, "x"]


def mn1(xs):
    return min(xs)

# lhl-case: mn1 [[3, 1, 2]]
# lhl-case: mn1 [[]]
# lhl-case: mn1 [[7]]
# lhl-case: mn1 ["zebra"]
# lhl-case: mn1 [{"tuple": [4, -4]}]
# lhl-case: mn1 [5]


def ops(a, b):
    return (a + b, a * 2, 3 * b, a == b, a != b)

# lhl-case: ops [[1, 2], [3]]
# lhl-case: ops [[], []]
# lhl-case: ops [[1], [1]]
# lhl-case: ops ["ab", "cd"]
# lhl-case: ops [{"tuple": [1]}, {"tuple": [2]}]
# lhl-case: ops [[1], {"tuple": [1]}]
# lhl-case: ops [[1], "a"]
# lhl-case: ops [[1, [2]], [1, [2]]]


def rep(xs, k):
    return (xs * k, k * xs)

# lhl-case: rep [[1, 2], 3]
# lhl-case: rep [[1, 2], 0]
# lhl-case: rep [[1, 2], -2]
# lhl-case: rep ["ab", 2]
# lhl-case: rep [{"tuple": [0]}, 2]
# lhl-case: rep [[1], true]
# lhl-case: rep [[1], [2]]


def order(a, b):
    return (a < b, a <= b, a > b, a >= b)

# lhl-case: order [[1, 2], [1, 3]]
# lhl-case: order [[1, 2], [1, 2]]
# lhl-case: order [[1, 2], [1]]
# lhl-case: order [[], []]
# lhl-case: order [[], [0]]
# lhl-case: order ["abc", "abd"]
# lhl-case: order ["", "a"]
# lhl-case: order ["B", "a"]
# lhl-case: order [{"tuple": [1, "a"]}, {"tuple": [1, "b"]}]
# lhl-case: order [[1, "a"], [2, 3]]
# lhl-case: order [[1, "a"], [1, 3]]
# lhl-case: order [[1], {"tuple": [1]}]
# lhl-case: order [[null], [null]]
# lhl-case: order [[null], [null, 1]]
# lhl-case: order [null, null]


def unpack(t):
    a, b = t
    return (b, a)

# lhl-case: unpack [{"tuple": [1, 2]}]
# lhl-case: unpack [[3, 4]]
# lhl-case: unpack ["xy"]
# lhl-case: unpack [[1]]
# lhl-case: unpack [[1, 2, 3]]
# lhl-case: unpack [5]


def nested(t):
    (a, b), c = t
    [d, e] = c
    return (a, b, d, e)

# lhl-case: nested [[[1, 2], [3, 4]]]
# lhl-case: nested [[[1, 2], [3]]]
