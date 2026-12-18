# expect-reject: shadows a builtin name
def ValueError(x):
    return x


def f():
    raise ValueError(7)
