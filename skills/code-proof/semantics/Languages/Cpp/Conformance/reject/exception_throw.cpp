// expect-reject: C++ exceptions
int f(int x) { if (x < 0) throw 1; return x; }
