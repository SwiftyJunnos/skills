// Records, exceptions and evaluation order together: nested records holding lists
// (references, so later mutation shows through), record arguments evaluated left to
// right with each argument's unboxing right after it (JLS 15.12.4.2, 5.3), the
// receiver of a list call evaluated before its arguments but dereferenced only after
// them (JLS 15.12.4.1, 15.12.4.4), operands of + and < left to right, compound
// assignment reading and unboxing its variable before the right-hand side
// (JLS 15.26.2), the first exception winning, and exceptions escaping nested calls.
import java.util.ArrayList;
import java.util.List;

class RecordsOrder {
    record Span(long lo, long hi) {}
    record Batch(Span span, List<Long> items, Long tag) {}
    record Two(Batch first, Batch second) {}

    static long checkArg(long x) {
        if (x < 0L) throw new IllegalArgumentException("negative");
        return x;
    }
    static long checkState(long x) {
        if (x > 100L) throw new IllegalStateException("large");
        return x;
    }
    static long checkBoth(long x) { return checkState(checkArg(x)); }

    // Both arguments may throw: the left one decides.
    static Span span(long a, long b) { return new Span(checkArg(a), checkState(b)); }
    // A null Long unboxed into a long component throws before the next argument runs.
    static Span spanBoxed(Long a, long b) { return new Span(a, checkState(b)); }
    static Batch batch(List<Long> xs, long lo, long hi, Long tag) {
        List<Long> view = xs.subList((int) checkArg(lo), (int) checkState(hi));
        return new Batch(new Span(lo, hi), view, tag);
    }
    // The record holds the list itself: adding afterwards shows in the result.
    static Batch aliased(List<Long> xs) {
        Batch b = new Batch(new Span(0L, 0L), xs, null);
        xs.add(7L);
        return b;
    }
    // A record holding a view of a list that is then structurally modified: the
    // view is stale (rendering it fails on both sides).
    static Batch staleView(List<Long> xs) {
        Batch b = new Batch(new Span(0L, 1L), xs.subList(0, 1), 1L);
        xs.add(9L);
        return b;
    }
    static long width(Batch b) { return b.span().hi() - b.span().lo(); }
    static long tagOr(Batch b, long d) { return b.tag() == null ? d : b.tag(); }
    // A null receiver: the argument is evaluated (and may throw) first.
    static long nullReceiver(long i) {
        List<Long> xs = null;
        return xs.get((int) checkArg(i));
    }
    // A null record in the left operand throws before the right operand runs.
    static long nullLeft(Batch b, long x) { return b.span().lo() + checkArg(x); }
    static boolean lessOrder(Long a, long b) { return a < checkArg(b); }
    // s += e reads and unboxes s first: a null s throws before e is evaluated.
    static Long compound(Long s, long x) {
        s += checkArg(x);
        return s;
    }
    // Several batches, an exception in the middle of the loop escapes the call.
    static List<Long> widths(List<Long> bounds) {
        List<Long> out = new ArrayList<>();
        for (int i = 0; i + 1 < bounds.size(); i++) {
            Span s = span(bounds.get(i), bounds.get(i + 1));
            out.add(s.hi() - s.lo());
        }
        return out;
    }
    static Two two(List<Long> xs) {
        Batch a = batch(xs, 0L, 1L, null);
        Batch b = batch(xs, 1L, 2L, 5L);
        return new Two(a, b);
    }
    static long twoTags(List<Long> xs) {
        Two t = two(xs);
        return tagOr(t.first(), -1L) + tagOr(t.second(), -1L);
    }
    static boolean sameSpan(Batch a, Batch b) { return a.span() == b.span(); }
    static boolean shareSpan(long lo) {
        Span s = new Span(lo, lo);
        Batch a = new Batch(s, null, null);
        Batch b = new Batch(s, null, 2L);
        return sameSpan(a, b) && a != b;
    }
}
// lhl-case: checkBoth [5]
// lhl-case: checkBoth [-5]
// lhl-case: checkBoth [500]
// lhl-case: span [1, 2]
// lhl-case: span [-1, 200]
// lhl-case: span [1, 200]
// lhl-case: span [-1, 2]
// lhl-case: spanBoxed [null, 200]
// lhl-case: spanBoxed [null, 2]
// lhl-case: spanBoxed [3, 200]
// lhl-case: spanBoxed [3, 4]
// lhl-case: batch [[1, 2, 3], 1, 3, null]
// lhl-case: batch [[1, 2, 3], -1, 300, 4]
// lhl-case: batch [[1, 2, 3], 2, 300, 4]
// lhl-case: batch [[1, 2, 3], 2, 1, 4]
// lhl-case: batch [[1, 2, 3], 0, 4, 4]
// lhl-case: batch [null, -1, 1, 4]
// lhl-case: batch [null, 0, 1, 4]
// lhl-case: aliased [[1]]
// lhl-case: aliased [null]
// lhl-case: staleView [[3, 4]]
// lhl-case: width [null]
// lhl-case: nullReceiver [-1]
// lhl-case: nullReceiver [0]
// lhl-case: nullLeft [null, -1]
// lhl-case: nullLeft [null, 1]
// lhl-case: lessOrder [null, -1]
// lhl-case: lessOrder [null, 1]
// lhl-case: lessOrder [0, 1]
// lhl-case: compound [null, -1]
// lhl-case: compound [1, -1]
// lhl-case: compound [9223372036854775807, 1]
// lhl-case: widths [[0, 3, 10, 50]]
// lhl-case: widths [[0, 3, -1, 50]]
// lhl-case: widths [[0, 3, 200, 50]]
// lhl-case: widths [[0, null]]
// lhl-case: widths [[]]
// lhl-case: two [[1, 2, 3]]
// lhl-case: two [[1]]
// lhl-case: twoTags [[1, 2, 3]]
// lhl-case: shareSpan [3]
