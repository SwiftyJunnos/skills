// expect-reject: the same object passed twice
// in and out passed on together: the analysis does not look through calls.
static void h(const int *in, int *out) { *out = *in + 1; }
static void g(const int *in, int *out) { h(in, out); }
int f(int x) {
  g(&x, &x);
  return x;
}
