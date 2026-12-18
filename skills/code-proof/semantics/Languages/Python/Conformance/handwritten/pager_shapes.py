"""The paging idiom: a cursor loop with tuple-returning helper and list accumulation."""


def page(items, cursor, size):
    end = min(cursor + size, len(items))
    chunk = items[cursor:end]
    nxt = end if end < len(items) else None
    return chunk, nxt


def collect(items, size):
    if size < 1:
        raise ValueError("size must be >= 1")
    out, cursor = [], 0
    while cursor is not None:
        chunk, cursor = page(items, cursor, size)
        out += chunk
    return out

# lhl-case: collect [[], 1]
# lhl-case: collect [[1, 2, 3, 4, 5], 1]
# lhl-case: collect [[1, 2, 3, 4, 5], 2]
# lhl-case: collect [[1, 2, 3, 4, 5], 5]
# lhl-case: collect [[1, 2, 3, 4, 5], 9]
# lhl-case: collect [[1, 2], 0]
# lhl-case: collect [[1, 2], -1]
# lhl-case: collect ["abcde", 2]
# lhl-case: collect [{"tuple": [1, 2, 3]}, 2]
# lhl-case: page [[1, 2, 3], 1, 1]
# lhl-case: page [[1, 2, 3], 5, 1]
# lhl-case: page [[1, 2, 3], -1, 2]
# lhl-case: page [[1, 2, 3], 0, -2]
# lhl-case: page [[1, 2, 3], null, 1]
