// expect-reject: reserved name abs (C library)
static int abs(int a) { return a < 0 ? -a : a; }
int f(int a) { return abs(a); }
