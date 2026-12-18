// expect-reject: enhanced for loops
import java.util.List;
class EnhancedFor {
    static long sum(List<Long> xs) {
        long s = 0L;
        for (long x : xs) s += x;
        return s;
    }
}
