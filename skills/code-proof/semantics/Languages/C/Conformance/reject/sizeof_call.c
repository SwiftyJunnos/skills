// expect-reject: sizeof of an expression with side effects
int g(int a) { return a; }
int f(int a) {
  return (int)sizeof(g(a));
}
