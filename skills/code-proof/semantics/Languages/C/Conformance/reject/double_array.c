// expect-reject: array of double
int f(int a) { double x[2] = {1.0, 2.0}; return a + (int)x[0]; }
