// expect-reject: integer literal of type long converted to int
static const int m = 2147483648;
int f(void) {
  return m;
}
