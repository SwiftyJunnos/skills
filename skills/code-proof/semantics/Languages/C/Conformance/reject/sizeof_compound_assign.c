// expect-reject: sizeof of an expression with side effects
int f(int a) {
  return (int)sizeof(a += 3) + a;
}
