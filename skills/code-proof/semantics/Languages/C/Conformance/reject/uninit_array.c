// expect-reject: declaration without an initializer of an array or struct
int f(int n) {
  int a[2];
  a[0] = n;
  return a[0];
}
