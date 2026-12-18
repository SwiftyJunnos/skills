// expect-reject: *p++ of a walked pointer in a loop condition, a conditional operand
static int first(const int *p, int n) {
  int x = 0;
  if (n < 1 || (x = *p++) > 0) return x;
  return p[0];
}
int f(int a, int b) { int v[2] = { a, b }; return first(v, 2); }
