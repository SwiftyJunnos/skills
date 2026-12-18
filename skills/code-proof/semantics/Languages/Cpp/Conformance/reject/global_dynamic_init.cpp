// expect-reject: constant initializer outside the slice
int g() { return 4; }
const int kLimit = g();
int f() { return kLimit; }
