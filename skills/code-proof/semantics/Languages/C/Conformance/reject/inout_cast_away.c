// expect-reject: the same object passed twice
// in is cast away and written: it is an out-parameter, not an in-parameter.
static void g(const int *in, int *out) { *out = *in; *(int *)in = 5; }
int f(int x) {
  g(&x, &x);
  return x;
}
