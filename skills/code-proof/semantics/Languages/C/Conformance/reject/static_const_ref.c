// expect-reject: constant initializer outside the slice
static const int base = 10;
static const int next = base + 1;
int f(void) {
  return next;
}
