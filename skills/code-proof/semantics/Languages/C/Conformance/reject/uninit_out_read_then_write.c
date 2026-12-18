// expect-reject: passed as &x to swap_in, which may read *p before writing it
static int swap_in(int v, int *p) {
  int old = *p;
  *p = v;
  return old;
}
int f(int a) {
  int x;
  swap_in(a, &x);
  return x;
}
