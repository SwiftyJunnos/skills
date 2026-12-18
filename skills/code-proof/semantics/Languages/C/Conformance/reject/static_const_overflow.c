// expect-reject: constant initializer with undefined behaviour
static const int big = 2147483647 + 1;
int f(void) {
  return big;
}
