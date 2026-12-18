// expect-reject: qualified type
int f(int x) { volatile int y = x; return y; }
