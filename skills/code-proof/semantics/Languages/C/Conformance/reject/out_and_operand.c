// expect-reject: a conditional operand
int down(int *p) { *p -= 1; return *p > 0; }
int f(int a, int c) {
  int r = c && down(&a);
  return r + a;
}
