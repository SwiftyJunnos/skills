// expect-reject: the same object passed twice
void both(int *p, int *q) { *p = 1; *q = 2; }
int f(int a) {
  both(&a, &a);
  return a;
}
