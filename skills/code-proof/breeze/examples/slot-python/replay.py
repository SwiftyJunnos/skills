"""The witness of Verify.lean, natively: a name whose hash picks index 8 or 9.

`hash` on str is salted per process; run with PYTHONHASHSEED=0 to reproduce.
Exits 42 when the bug shows, 0 when it does not (`breeze_replay.py`).
"""

import sys

from slot import slot

for k in range(1000):
    name = f"n{k}"
    try:
        slot(name)
    except IndexError as e:
        print(f"slot({name!r}) raises IndexError: {e}")
        sys.exit(42)
else:
    print("no failing name in 1000 tries")
