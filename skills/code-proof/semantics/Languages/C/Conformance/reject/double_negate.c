// expect-reject: operator - at type double
int f(int a) { double x = a; return (int)-x; }
