// expect-reject: method RecordEquals.P.equals(java.lang.Object)
class RecordEquals {
    record P(long a) {}
    static boolean same(long a) { return new P(a).equals(new P(a)); }
}
