// expect-reject: constexpr reference
int f(int x) { static constexpr int k = 3; constexpr const int& r = k; return x + r; }
