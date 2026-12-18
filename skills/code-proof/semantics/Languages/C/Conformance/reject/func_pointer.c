// expect-reject: pointer type
int g(int x) {
  return x;
}
int f(int a) {
  int (*p)(int) = g;
  return p(a);
}
