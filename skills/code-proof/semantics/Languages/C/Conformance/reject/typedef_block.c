// expect-reject: typedef in a block
int f(int a) {
  typedef unsigned u;
  u b = a;
  return (int)b;
}
