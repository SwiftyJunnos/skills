// expect-reject: temporary object with cleanups
template <typename T> T apply(T x) { return [](T y) { return y + 1; }(x); }
int f(int x) { return apply(x); }
