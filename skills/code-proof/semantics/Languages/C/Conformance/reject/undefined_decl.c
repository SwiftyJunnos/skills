// expect-reject: function g declared but not defined
int g(int a);
int f(int a) {
  return g(a);
}
