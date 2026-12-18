// expect-reject: explicit template specialization
template <typename T> T id(T x) { return x; }
template <> int id<int>(int x) { return x + 1; }
int f(int x) { return id(x); }
