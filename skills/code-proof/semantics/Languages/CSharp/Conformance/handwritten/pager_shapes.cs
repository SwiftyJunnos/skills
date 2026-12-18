// A cursor-paging idiom: a window of a list from a position,
// the next position or null at the end, and a loop collecting every window.
// `NextAfter` advances to end + 1 (skips an element), `NextAt` to end.
using System;
using System.Collections.Generic;

static class Shapes {
    static (List<long> chunk, long? after) NextAfter(List<long> src, long pos, long width) {
        long stop = Math.Min(pos + width, src.Count);
        List<long> chunk = src.GetRange((int)pos, (int)(stop - pos));
        long? after = stop < src.Count ? stop + 1 : null;
        return (chunk, after);
    }

    static (List<long> chunk, long? after) NextAt(List<long> src, long pos, long width) {
        long stop = Math.Min(pos + width, src.Count);
        List<long> chunk = src.GetRange((int)pos, (int)(stop - pos));
        long? after = stop < src.Count ? stop : null;
        return (chunk, after);
    }

    static List<long> CollectAfter(List<long> src, long width) {
        if (width < 1) throw new ArgumentException("width must be >= 1");
        List<long> acc = new List<long>();
        long? pos = 0;
        while (pos.HasValue) {
            var (chunk, after) = NextAfter(src, pos.Value, width);
            acc.AddRange(chunk);
            pos = after;
        }
        return acc;
    }

    static List<long> CollectAt(List<long> src, long width) {
        if (width < 1) throw new ArgumentException("width must be >= 1");
        var acc = new List<long>();
        long? pos = 0;
        while (pos != null) {
            (List<long> chunk, long? after) = NextAt(src, (long)pos, width);
            acc.AddRange(chunk);
            pos = after;
        }
        return acc;
    }

    // Counts the windows; the window list itself is discarded.
    static int Windows(List<long> src, long width) {
        if (width < 1) throw new ArgumentOutOfRangeException("width");
        int n = 0;
        long? pos = 0;
        do {
            var (_, after) = NextAt(src, pos ?? 0, width);
            n++;
            pos = after;
        } while (pos.HasValue);
        return n;
    }
}
// lhl-case: CollectAfter [[0, 1], 1]
// lhl-case: CollectAt [[0, 1], 1]
// lhl-case: CollectAfter [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: CollectAt [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: CollectAfter [[0, 1, 2, 3, 4, 5], 2]
// lhl-case: CollectAt [[0, 1, 2, 3, 4, 5], 4]
// lhl-case: CollectAfter [[], 1]
// lhl-case: CollectAt [[], 3]
// lhl-case: CollectAfter [[7], 1]
// lhl-case: CollectAfter [[0, 1], 0]
// lhl-case: CollectAt [[0, 1], 0]
// lhl-case: CollectAfter [[0, 1], -1]
// lhl-case: CollectAt [[0, 1], -9223372036854775808]
// lhl-case: CollectAt [[0, 1], 9223372036854775807]
// lhl-case: CollectAfter [[0, 1, 2], 9223372036854775807]
// lhl-case: NextAfter [[0, 1], 0, 1]
// lhl-case: NextAt [[0, 1], 0, 1]
// lhl-case: NextAfter [[0, 1], 2, 1]
// lhl-case: NextAfter [[0, 1], 3, 1]
// lhl-case: NextAt [[0, 1], 4294967296, 1]
// lhl-case: NextAt [[0, 1], 4294967297, 1]
// lhl-case: NextAt [[0, 1], -1, 1]
// lhl-case: NextAt [[0, 1], 1, 9223372036854775807]
// lhl-case: NextAt [[0, 1], 9223372036854775807, 1]
// lhl-case: NextAt [[0, 1], 0, -1]
// lhl-case: NextAfter [[0, 1, 2], 1, 0]
// lhl-case: NextAt [[0, 1, 2], 2147483647, 1]
// lhl-case: NextAt [[0, 1, 2], 2147483648, 1]
// lhl-case: Windows [[0, 1, 2, 3, 4], 2]
// lhl-case: Windows [[], 2]
// lhl-case: Windows [[0], 0]
