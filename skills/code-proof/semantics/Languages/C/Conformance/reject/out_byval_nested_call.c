// expect-reject: the same object passed twice or read beside the call
static int bump(int *p, int old) { *p = old + 1; return old; }
static int add(int a, int b) { return a + b; }
int f(int x) {
  int r = add(bump(&x, 1), x);
  return r;
}
