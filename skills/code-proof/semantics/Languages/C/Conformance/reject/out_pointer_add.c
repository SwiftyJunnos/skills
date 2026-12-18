// expect-reject: pointer arithmetic
int second(const int *p) { return *(p + 1); }
int f(int a) { return second(&a); }
