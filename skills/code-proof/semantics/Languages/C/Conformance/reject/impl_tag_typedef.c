// expect-reject: reserved name tm (C library)
// lhl-implementation
typedef int tm;
tm f(tm a) { return a; }
