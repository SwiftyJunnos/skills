// expect-reject: method java.util.List.remove(int)
import java.util.List;
class ListRemove {
    static long first(List<Long> xs) { return xs.remove(0); }
}
