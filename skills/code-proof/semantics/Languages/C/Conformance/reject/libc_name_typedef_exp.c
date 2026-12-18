// expect-reject: reserved name exp (C library)
typedef int exp;
int f(exp a) { return a; }
