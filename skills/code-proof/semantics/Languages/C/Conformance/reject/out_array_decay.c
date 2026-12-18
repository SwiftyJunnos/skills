// expect-reject: pointer argument other than &x
void set(int *p) { *p = 1; }
int f(int a) {
  int b[2] = {a, a};
  set(b);
  return b[0];
}
