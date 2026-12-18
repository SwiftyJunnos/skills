// expect-reject: does not compile
int f(int a) {
  return ({ int b = a; b + 1; });
}
