// expect-reject: the same object passed twice
// The write *out += 1 inside the expression may precede the read of *in.
static void g(const int *in, int *out) { int t = (*out += 1) + *in; *out = t; }
int f(int x) {
  g(&x, &x);
  return x;
}
