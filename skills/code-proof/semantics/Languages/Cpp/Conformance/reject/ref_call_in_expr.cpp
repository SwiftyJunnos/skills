// expect-reject: non-const reference parameter inside an expression
int inc(int& x) { x += 1; return x; }
int f(int x) { return inc(x) + 1; }
