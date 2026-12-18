// expect-reject: constexpr/consteval function
template <typename T> constexpr T sq(T x) { return x * x; }
int f(int x) { return sq(x); }
