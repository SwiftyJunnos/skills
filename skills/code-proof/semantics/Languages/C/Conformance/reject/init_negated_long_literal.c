// expect-reject: integer literal of type long converted to int
int f(void) {
  int x = 0;
  x = -2147483649;
  return x;
}
