// expect-reject: integer literal of type long
int f(void) {
  int x = -2147483648;
  return x;
}
