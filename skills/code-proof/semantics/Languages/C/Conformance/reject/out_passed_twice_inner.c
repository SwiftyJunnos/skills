// expect-reject: the same object passed twice
void both(int *p, int *q) { *p = 1; *q = 2; }
void twice(int *p) { both(p, p); }
int f(int a) {
  twice(&a);
  return a;
}
