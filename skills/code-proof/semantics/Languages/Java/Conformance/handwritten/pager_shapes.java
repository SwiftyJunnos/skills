// A cursor-paging idiom: a window method returning a record (the
// chunk, a subList view, and the next start, null at the end) and a collector that
// loops until the start is null, appending each chunk with addAll. `windowAfter`
// skips one item per window (next = stop + 1), `windowAt` does not (next = stop).
import java.util.ArrayList;
import java.util.List;

class PagerShapes {
    record Window(List<Long> chunk, Long next) {}

    static Window windowAt(List<Long> items, long from, long width) {
        long stop = Math.min(from + width, items.size());
        List<Long> chunk = items.subList((int) from, (int) stop);
        Long next = stop < items.size() ? stop : null;
        return new Window(chunk, next);
    }

    static Window windowAfter(List<Long> items, long from, long width) {
        long stop = Math.min(from + width, items.size());
        List<Long> chunk = items.subList((int) from, (int) stop);
        Long next = stop < items.size() ? stop + 1 : null;
        return new Window(chunk, next);
    }

    static List<Long> gatherAt(List<Long> items, long width) {
        if (width < 1) {
            throw new IllegalArgumentException("width must be >= 1");
        }
        List<Long> acc = new ArrayList<>();
        Long from = 0L;
        while (from != null) {
            Window w = windowAt(items, from, width);
            acc.addAll(w.chunk());
            from = w.next();
        }
        return acc;
    }

    static List<Long> gatherAfter(List<Long> items, long width) {
        if (width < 1) {
            throw new IllegalArgumentException("width must be >= 1");
        }
        List<Long> acc = new ArrayList<>();
        Long from = 0L;
        while (from != null) {
            Window w = windowAfter(items, from, width);
            acc.addAll(w.chunk());
            from = w.next();
        }
        return acc;
    }

    // The number of windows the collector takes.
    static int countAfter(List<Long> items, long width) {
        int n = 0;
        Long from = 0L;
        while (from != null) {
            n++;
            from = windowAfter(items, from, width).next();
        }
        return n;
    }
}
// lhl-case: gatherAfter [[0, 1], 1]
// lhl-case: gatherAt [[0, 1], 1]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4], 1]
// lhl-case: gatherAt [[0, 1, 2, 3, 4], 1]
// lhl-case: gatherAfter [[0, 1, 2, 3, 4], 2]
// lhl-case: gatherAt [[0, 1, 2, 3, 4], 2]
// lhl-case: gatherAfter [[], 3]
// lhl-case: gatherAt [[], 3]
// lhl-case: gatherAt [[5, null, 7], 2]
// lhl-case: gatherAfter [[0, 1], 0]
// lhl-case: gatherAt [[0, 1], 0]
// lhl-case: gatherAfter [[0, 1], -1]
// lhl-case: gatherAt [[0, 1], -9223372036854775808]
// lhl-case: gatherAt [null, 1]
// lhl-case: gatherAt [[0, 1, 2], 9223372036854775807]
// lhl-case: gatherAfter [[0, 1, 2], 9223372036854775807]
// lhl-case: windowAt [[0, 1], 3, 1]
// lhl-case: windowAt [[0, 1], 2, 1]
// lhl-case: windowAfter [[0, 1], 1, 1]
// lhl-case: windowAt [[0, 1], -1, 1]
// lhl-case: windowAt [[0, 1], 1, 9223372036854775807]
// lhl-case: windowAt [[0, 1], 4294967296, 1]
// lhl-case: windowAt [[0, 1], 4294967297, 1]
// lhl-case: windowAt [[0, 1, 2], 2, -1]
// lhl-case: windowAt [[0, 1], 9223372036854775807, 1]
// lhl-case: countAfter [[0, 1, 2, 3, 4, 5], 1]
// lhl-case: countAfter [[0, 1, 2, 3, 4, 5], 2]
