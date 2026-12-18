// expect-reject: compound assignment
int f(int a) { double x = a; x += 1.0; return (int)x; }
