// expect-reject: constant initializer with undefined behaviour
#include <climits>
const int kTooBig = INT_MAX + 1;
int f() { return kTooBig; }
