// expect-reject: the same object passed twice
// *out is written by the inner call, then *in read.
static void set(int *o) { *o = 7; }
static void g(const int *in, int *out) { set(out); *out += *in; }
int f(int x) {
  g(&x, &x);
  return x;
}
