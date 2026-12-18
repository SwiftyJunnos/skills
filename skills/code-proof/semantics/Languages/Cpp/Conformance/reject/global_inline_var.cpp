// expect-reject: inline variable
inline constexpr int kLimit = 5;
int f() { return kLimit; }
