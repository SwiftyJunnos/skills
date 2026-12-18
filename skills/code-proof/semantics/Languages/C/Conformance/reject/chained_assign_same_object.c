// expect-reject: multiple unsequenced modifications
int f(int a) {
  int x = a;
  x = x = a + 1;
  return x;
}
