// expect-reject: the same object passed twice
// A while loop: no counter, so the iterations are not known to be disjoint.
static void acc(const int *in, int *out, int n) {
  while (n > 0) { *out = *in + 1; n--; }
}
int f(int x) {
  acc(&x, &x, 3);
  return x;
}
