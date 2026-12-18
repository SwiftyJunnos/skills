// expect-reject: lambdas
import java.util.ArrayList;
import java.util.List;
class Lambda {
    static List<Long> f(List<Long> xs) { xs.removeIf(x -> x < 0L); return xs; }
}
