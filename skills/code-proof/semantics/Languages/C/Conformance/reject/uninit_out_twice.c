// expect-reject: the same object passed twice
static void set2(int *p, int *q) { *p = 1; *q = 2; }
int f(void) {
  int x;
  set2(&x, &x);
  return x;
}
