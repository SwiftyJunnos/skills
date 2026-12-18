// ArrayList and its subList views: aliasing, writes through views, structural
// changes through a view (visible in the parent and every ancestor view),
// invalidation of views by a structural change elsewhere
// (ConcurrentModificationException), the order of the bounds checks, copies made by
// new ArrayList<>(c), null receivers and null elements.
import java.util.ArrayList;
import java.util.List;

class Lists {
    static List<Long> alias(List<Long> xs) {
        List<Long> ys = xs;
        ys.add(9L);
        return xs;
    }
    static boolean sameRef(List<Long> xs) {
        List<Long> ys = xs;
        List<Long> zs = new ArrayList<>(xs);
        return ys == xs && zs != xs;
    }
    static List<Long> copy(List<Long> xs) {
        List<Long> c = new ArrayList<>(xs);
        c.add(1L);
        xs.set(0, 7L);
        return c;
    }
    static List<Long> writeThrough(List<Long> xs) {
        List<Long> v = xs.subList(1, 3);
        v.set(0, 100L);
        v.add(200L);
        return xs;
    }
    static int viewSizeAfterAdd(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        v.add(5L);
        v.addAll(xs.subList(0, 0));
        return v.size() + xs.size();
    }
    static List<Long> nested(List<Long> xs) {
        List<Long> v = xs.subList(1, 4);
        List<Long> w = v.subList(1, 2);
        w.add(50L);
        w.set(0, 40L);
        return v;
    }
    static int nestedSizes(List<Long> xs) {
        List<Long> v = xs.subList(1, 4);
        List<Long> w = v.subList(1, 2);
        w.add(50L);
        return v.size() + w.size() + xs.size();
    }
    static long invalidated(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        xs.add(3L);
        return v.get(0);
    }
    static int invalidatedSize(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        xs.addAll(new ArrayList<>());
        return v.size();
    }
    static boolean setKeepsView(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        xs.set(0, 8L);
        return v.get(0) == 8L;
    }
    static int siblingInvalidated(List<Long> xs) {
        List<Long> v = xs.subList(0, 2);
        List<Long> w = xs.subList(0, 2);
        v.add(1L);
        return w.size();
    }
    static int childOfStale(List<Long> xs) {
        List<Long> v = xs.subList(0, 2);
        List<Long> w = v.subList(0, 1);
        v.add(1L);
        return w.size();
    }
    static List<Long> addAllSelf(List<Long> xs) {
        xs.addAll(xs);
        return xs;
    }
    static List<Long> addAllView(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        v.addAll(v);
        return xs;
    }
    static List<Long> addAllStale(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        xs.add(0L);
        xs.addAll(v);
        return xs;
    }
    static long getAt(List<Long> xs, int i) { return xs.get(i); }
    static Long getBoxed(List<Long> xs, int i) { return xs.get(i); }
    static Long setAt(List<Long> xs, int i, Long v) { return xs.set(i, v); }
    static List<Long> sub(List<Long> xs, int a, int b) { return xs.subList(a, b); }
    static List<Long> subSub(List<Long> xs, int a, int b) { return xs.subList(1, 3).subList(a, b); }
    static boolean empty(List<Long> xs) { return xs.isEmpty() || xs.subList(0, 0).isEmpty(); }
    static boolean addResult(List<Long> xs) { return xs.add(null) && !xs.addAll(new ArrayList<>()); }
    static int sizeOfNull(List<Long> xs) {
        List<Long> n = null;
        return n.size();
    }
    // the argument list is evaluated before the null receiver is checked
    static long nullRecvArgFirst(List<Long> xs) {
        List<Long> n = null;
        return n.get(xs.subList(0, 2).size());
    }
    // a result holding a view the method itself invalidated: rendering it throws
    static List<Long> staleResult(List<Long> xs) {
        List<Long> v = xs.subList(0, 1);
        xs.add(1L);
        return v;
    }
    static long addAllNull(List<Long> xs) {
        List<Long> n = null;
        xs.addAll(n);
        return 0L;
    }
}
// lhl-case: alias [[1, 2]]
// lhl-case: sameRef [[1]]
// lhl-case: copy [[1, 2]]
// lhl-case: writeThrough [[1, 2, 3, 4]]
// lhl-case: viewSizeAfterAdd [[1, 2]]
// lhl-case: nested [[0, 1, 2, 3, 4]]
// lhl-case: nestedSizes [[0, 1, 2, 3, 4]]
// lhl-case: invalidated [[1]]
// lhl-case: invalidatedSize [[1]]
// lhl-case: setKeepsView [[1]]
// lhl-case: siblingInvalidated [[1, 2]]
// lhl-case: childOfStale [[1, 2]]
// lhl-case: addAllSelf [[1, 2]]
// lhl-case: addAllView [[1, 2]]
// lhl-case: addAllStale [[1, 2]]
// lhl-case: getAt [[1, 2], 1]
// lhl-case: getAt [[1, 2], 2]
// lhl-case: getAt [[1, 2], -1]
// lhl-case: getAt [[null], 0]
// lhl-case: getBoxed [[null], 0]
// lhl-case: setAt [[1, 2], 0, null]
// lhl-case: setAt [[1, 2], 2, 5]
// lhl-case: sub [[1, 2, 3], 1, 1]
// lhl-case: sub [[1, 2, 3], 2, 1]
// lhl-case: sub [[1, 2, 3], -1, 4]
// lhl-case: sub [[1, 2, 3], 0, 4]
// lhl-case: sub [[1, 2, 3], 3, 3]
// lhl-case: subSub [[1, 2, 3, 4], 0, 2]
// lhl-case: subSub [[1, 2, 3, 4], 0, 3]
// lhl-case: subSub [[1, 2, 3, 4], 2, 1]
// lhl-case: empty [[]]
// lhl-case: empty [[1]]
// lhl-case: addResult [[]]
// lhl-case: sizeOfNull [[]]
// lhl-case: nullRecvArgFirst [[1]]
// lhl-case: addAllNull [[1]]
// lhl-case: staleResult [[1, 2]]
