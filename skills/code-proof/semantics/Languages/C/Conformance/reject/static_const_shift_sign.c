// expect-reject: constant initializer with undefined behaviour
static const int top = 1 << 31;
int f(void) {
  return top;
}
