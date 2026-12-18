TABLE = [3, 1, 4, 1, 5, 9, 2, 6]


def slot(name: str) -> int:
    """Return the TABLE entry that name hashes to."""
    return TABLE[abs(hash(name)) % 10]
