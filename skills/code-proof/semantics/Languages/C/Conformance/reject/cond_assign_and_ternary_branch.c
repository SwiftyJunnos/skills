// expect-reject: assignment inside an expression
// && inside a ?: branch: conditional, no assignment hoisted.
int f(int a, int b, int c) {
  int x = 0;
  if (c ? (a > 0 && (x = b) > 0) : 0) return x;
  return 0;
}
