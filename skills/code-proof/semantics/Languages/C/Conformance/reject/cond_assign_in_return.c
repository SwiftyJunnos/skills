// expect-reject: assignment inside an expression
int f(int a) {
  int x = 0;
  return (x = a) + 1;
}
