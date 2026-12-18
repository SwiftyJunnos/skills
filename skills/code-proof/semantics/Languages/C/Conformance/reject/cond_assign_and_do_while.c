// expect-reject: assignment inside an expression
int f(int a, int b) {
  int x = 0;
  do { a--; } while (a > 0 && (x = b + a) > 3);
  return x;
}
