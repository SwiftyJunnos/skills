// expect-reject: constant initializer with undefined behaviour
static const unsigned m[2] = {1u, 1u << 32};
unsigned f(int i) {
  return m[i];
}
