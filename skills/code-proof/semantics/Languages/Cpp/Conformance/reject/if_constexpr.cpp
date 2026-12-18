// expect-reject: if constexpr
template <int N> int g(int x) { if constexpr (N > 0) { return x + N; } else { return x; } }
int f(int x) { return g<1>(x); }
