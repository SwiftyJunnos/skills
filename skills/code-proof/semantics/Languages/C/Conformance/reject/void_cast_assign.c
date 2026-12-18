// expect-reject: assignment inside an expression
int f(int a) {
  int b = 0;
  (void)(b = a);
  return b;
}
