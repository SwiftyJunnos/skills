// expect-reject: the same object passed twice or read beside the call
static int bump(int *p, int old) { *p = old + 1; return old; }
int f(int x) {
  return bump(&x, x) + x;
}
