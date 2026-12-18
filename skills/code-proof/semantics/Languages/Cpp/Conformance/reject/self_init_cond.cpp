// expect-reject: own initializer
int f() { int x = (0 ? x : 1); return x; }
