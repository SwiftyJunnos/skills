// expect-reject: read beside the call or assignment
int f(int a) {
  int t[2] = {a, 1};
  t[0] += (t[0] >>= 1);
  return t[0];
}
