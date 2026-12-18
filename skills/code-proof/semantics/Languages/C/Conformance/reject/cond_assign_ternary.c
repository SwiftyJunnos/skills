// expect-reject: assignment inside an expression
int f(int a, int b) {
  int x = 0;
  if (a ? (x = b) : 0) return x;
  return 0;
}
