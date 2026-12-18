// expect-reject: passed as &x to outer, which may read *q before writing it
static void bump(int *r) { *r += 1; }
static void outer(int *q) { bump(q); }
int f(int a) {
  int x;
  outer(&x);
  return x + a;
}
