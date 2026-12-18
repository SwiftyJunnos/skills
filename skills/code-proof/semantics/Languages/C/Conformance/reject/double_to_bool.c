// expect-reject: a double used as a condition
int f(int a) { double x = a; if (x) return 1; return 0; }
