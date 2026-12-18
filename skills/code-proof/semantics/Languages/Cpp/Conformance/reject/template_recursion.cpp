// expect-reject: recursion
template <typename T> T down(T x) { return x > 0 ? down(x - 1) : x; }
int f(int x) { return down(x); }
