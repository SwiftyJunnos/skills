// expect-reject: out-of-bounds
int f() { int a[3] = {1, 2, 3}; int& r = a[3]; return r; }
