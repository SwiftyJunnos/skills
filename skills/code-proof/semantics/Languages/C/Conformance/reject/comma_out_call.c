// expect-reject: or a comma operand inside an expression
void set(int *p) { *p = 1; }
int g(int *p) { set(p); return 2; }
int f(int a) {
  int b = (a + 1, g(&a));
  return a + b;
}
