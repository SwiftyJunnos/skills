// expect-reject: unsequenced call and operation that may fail
int g(int x) { return x + 1; }
int f(int x) { return g(x) + (10 / x); }
