// expect-reject: type float outside the slice
int f(int a) { float x = a; return (int)x; }
