// expect-reject: == or != between two Long boxes
// Long == Long compares box identity: true for 127, false for 128 under the pinned
// cache, and Long's cache is fixed while Integer's follows -XX:AutoBoxCacheMax.
class BoxIdentity {
    static boolean same(Long a, Long b) {
        return a == b;
    }
}
