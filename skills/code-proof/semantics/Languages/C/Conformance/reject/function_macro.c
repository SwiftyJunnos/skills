// expect-reject: function-like macro
#define TWICE(x) ((x) + (x))
int f(int a) {
  return TWICE(a);
}
