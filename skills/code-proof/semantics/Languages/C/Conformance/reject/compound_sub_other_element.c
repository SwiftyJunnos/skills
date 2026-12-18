// expect-reject: unsequenced call and operation that may fail
int f(int i) {
  int t[2] = {4, 5};
  int r = t[1 - i] + (t[i] -= 1);
  return r;
}
