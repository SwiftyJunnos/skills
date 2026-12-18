// expect-reject: record bodies
class RecordBody {
    record P(long a) {
        P { if (a < 0L) throw new IllegalArgumentException(); }
    }
    static P mk(long a) { return new P(a); }
}
