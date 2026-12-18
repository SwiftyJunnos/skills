// expect-reject: constant initializer with undefined behaviour
const int kZero = 0;
const int kBad = 10 / kZero;
int f() { return kBad; }
