// expect-reject: try/catch
class TryCatch {
    static long safe(long a) {
        try { return a; } catch (RuntimeException e) { return 0L; }
    }
}
