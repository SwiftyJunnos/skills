// expect-reject: a conditional operand
int down(int *p) { *p -= 1; return *p; }
int f(int a, int c) {
  int r = c ? down(&a) : 0;
  return r;
}
