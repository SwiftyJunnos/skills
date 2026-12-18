// expect-reject: unsequenced calls
int g(int x) { return x + 1; }
int f(int x) { return g(x) + g(-x); }
