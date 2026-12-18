// expect-reject: address-of operator outside an argument
int f(int a) {
  int b = 0 [&a];
  return b;
}
