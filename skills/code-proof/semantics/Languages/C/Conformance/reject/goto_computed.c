// expect-reject: does not compile
int f(int a) {
  void *p = &&out;
  if (a) goto *p;
  return 0;
out:
  return 1;
}
