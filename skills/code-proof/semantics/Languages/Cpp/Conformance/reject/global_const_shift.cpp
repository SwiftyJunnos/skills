// expect-reject: constant initializer with undefined behaviour
const int kBad = 1 << 32;
int f() { return kBad; }
