// expect-reject: temporary object
struct s { int a[2]; };
struct s mk(int x) {
  struct s r = {{x, x}};
  return r;
}
int f(int i) {
  return mk(1).a[i];
}
