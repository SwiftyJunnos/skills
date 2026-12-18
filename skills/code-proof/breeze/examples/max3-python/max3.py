def max2(a: int, b: int) -> int:
    return a if a >= b else b


def max3(a: int, b: int, c: int) -> int:
    """Return the largest of a, b and c."""
    return max2(max2(a, b), c)


assert max3(1, 5, 3) == 5
assert max3(-2, -7, -2) == -2
