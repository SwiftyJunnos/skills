// expect-reject: into a block
int f(int a) {
  int s = 0;
  goto body;
  while (a > 0) {
  body:
    s += a;
    a--;
  }
  return s;
}
