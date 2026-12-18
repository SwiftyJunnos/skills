// expect-reject: template
template <typename T> using Same = T;
int f(Same<int> x) { return x; }
