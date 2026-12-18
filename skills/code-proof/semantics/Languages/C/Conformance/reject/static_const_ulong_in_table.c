// expect-reject: integer literal of type long converted to int
static const int t[2] = {1, 4294967296};
int f(int i) {
  return t[i];
}
