// expect-reject: pointer conversion
int f(int a) {
  int *q = 0;
  return a + (q != 0);
}
