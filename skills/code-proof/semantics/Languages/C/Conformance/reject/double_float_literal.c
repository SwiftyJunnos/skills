// expect-reject: floating-point, fixed-point or complex conversion
int f(int a) { double x = 1.5f; return a + (int)x; }
