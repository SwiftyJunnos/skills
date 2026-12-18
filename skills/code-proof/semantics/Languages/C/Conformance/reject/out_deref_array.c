// expect-reject: pointer dereference of other than a pointer parameter
int f(int a) {
  int b[2] = {a, a};
  return *b;
}
