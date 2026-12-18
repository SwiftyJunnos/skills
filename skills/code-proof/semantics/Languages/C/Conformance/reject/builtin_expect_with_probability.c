// expect-reject: compiler builtin __builtin_expect_with_probability
// The probability variant takes a double: outside the slice.
int f(int x) {
  if (__builtin_expect_with_probability(x != 0, 1, 0.9)) return 1;
  return 0;
}
