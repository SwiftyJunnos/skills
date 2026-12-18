// expect-reject: result of __builtin_add_overflow of a ArraySubscriptExpr
int f(int a) {
  int t[2] = { 0, 0 };
  if (__builtin_add_overflow(a, 1, &t[0])) return -1;
  return t[0];
}
