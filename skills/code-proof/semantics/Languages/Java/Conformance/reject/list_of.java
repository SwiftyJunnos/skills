// expect-reject: method java.util.List.<E>of(E,E)
import java.util.List;
class ListOf {
    static List<Long> two() { return List.of(1L, 2L); }
}
