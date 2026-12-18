// expect-reject: rvalue reference
int f(int&& x) { return x; }
