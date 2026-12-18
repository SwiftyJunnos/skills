// expect-reject: read of x, which may be uninitialised
static int set(int *p) { *p = 1; return 0; }
int f(void) {
  int x;
  int r = set(&x) + x;
  return r;
}
