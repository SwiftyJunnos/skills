// expect-reject: volatile
int f(int v) {
  volatile int a;
  int b;
  b = a = v;
  return b;
}
