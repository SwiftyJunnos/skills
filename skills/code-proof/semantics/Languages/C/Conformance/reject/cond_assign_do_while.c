// expect-reject: assignment inside an expression
int f(int a) {
  int x = 0;
  do { a--; } while ((x = a) > 0);
  return x;
}
