// expect-reject: compound assignment inside an expression in a loop condition
int f(int a) {
  while ((a -= 1) > 0) {
  }
  return a;
}
