# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""The `max_stack` and `max_locals` of every method of a JVM class file (JVMS 4.1,
4.7.3), read from the bytes the pinned compiler wrote. Standard library only."""

from __future__ import annotations

import struct


class ClassFormat(Exception):
    pass


def frames(data: bytes) -> dict[str, tuple[int, int]]:
    """`{method name: (max_stack, max_locals)}` for the methods with a `Code`
    attribute; for a name declared more than once (a synthetic bridge such as
    `main(String[])`, or overloads the frontend rejects anyway) the largest of
    each."""
    pos = 0

    def u(n: int) -> int:
        nonlocal pos
        if pos + n > len(data):
            raise ClassFormat("truncated class file")
        v = int.from_bytes(data[pos:pos + n], "big")
        pos += n
        return v

    if u(4) != 0xCAFEBABE:
        raise ClassFormat("not a class file")
    u(2), u(2)
    count = u(2)
    utf8: dict[int, str] = {}
    i = 1
    while i < count:
        tag = u(1)
        if tag == 1:
            n = u(2)
            utf8[i] = data[pos:pos + n].decode("utf-8", "replace")
            pos += n
        elif tag in (3, 4, 9, 10, 11, 12, 17, 18):
            pos += 4
        elif tag in (5, 6):
            pos += 8
            i += 1
        elif tag in (7, 8, 16, 19, 20):
            pos += 2
        elif tag == 15:
            pos += 3
        else:
            raise ClassFormat(f"constant pool tag {tag}")
        i += 1
    u(2), u(2), u(2)
    n = u(2)
    pos += 2 * n

    def skip_attrs() -> None:
        nonlocal pos
        for _ in range(u(2)):
            u(2)
            n = u(4)
            pos += n

    for _ in range(u(2)):
        u(2), u(2), u(2)
        skip_attrs()
    out: dict[str, tuple[int, int]] = {}
    for _ in range(u(2)):
        u(2)
        name = utf8[u(2)]
        u(2)
        for _ in range(u(2)):
            aname = utf8[u(2)]
            alen = u(4)
            if aname == "Code":
                ms, ml = struct.unpack(">HH", data[pos:pos + 4])
                old = out.get(name, (0, 0))
                out[name] = (max(old[0], ms), max(old[1], ml))
            pos += alen
    return out
