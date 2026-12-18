"""Native driver for the native-run check: max3.py on every case of cases.txt.
Prints `[x y z] => result`, or `=> FAULT` if the call raises."""

import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from max3 import max3  # noqa: E402

for line in (here / "cases.txt").read_text().splitlines():
    if line.startswith("#"):
        continue
    args = [int(t) for t in line.split()]
    try:
        res = str(max3(*args))
    except Exception:  # any native fault is one outcome here
        res = "FAULT"
    print(f"[{' '.join(map(str, args))}] => {res}")
