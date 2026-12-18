// expect-reject: typedef of int[4] outside the slice
typedef int quad[4];
int f(int a) {
  quad q = {a};
  return q[0];
}
