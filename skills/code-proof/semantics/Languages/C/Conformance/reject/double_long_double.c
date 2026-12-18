// expect-reject: type long double outside the slice
int f(int a) { long double x = a; return (int)x; }
