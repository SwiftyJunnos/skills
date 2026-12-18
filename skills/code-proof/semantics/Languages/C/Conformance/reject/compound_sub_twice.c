// expect-reject: unsequenced calls
int f(int a) {
  int t[2] = {a, a};
  int r = (t[0] += 1) + (t[1] += 2);
  return r;
}
