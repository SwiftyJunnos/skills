// expect-reject: array length
int f() { int a[4097]{}; return a[0]; }
