// expect-reject: of another type than the elements
int f() { int a[3] = {1, 2, 3}; long s = 0; for (long x : a) s += x; return static_cast<int>(s); }
