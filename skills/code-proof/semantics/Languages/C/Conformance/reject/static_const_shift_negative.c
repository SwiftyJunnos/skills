// expect-reject: constant initializer with undefined behaviour
static const long m = -1L << 3;
long f(void) {
  return m;
}
