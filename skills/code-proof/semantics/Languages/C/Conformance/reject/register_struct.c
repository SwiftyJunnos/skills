// expect-reject: register on an object of type struct s
struct s { int a[2]; };
int f(int i) {
  register struct s v = { { 1, 2 } };
  return v.a[i & 1];
}
