// expect-reject: default argument on reference parameter
int f(const int& x = 1) { return x; }
int g() { return f(); }
