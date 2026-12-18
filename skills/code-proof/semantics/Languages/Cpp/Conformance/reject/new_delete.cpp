// expect-reject: dynamic allocation
int f(int x) { int* p = new int(x); int r = *p; delete p; return r; }
