// expect-reject: reserved name ENUM_X
enum e { ENUM_X };
int f(int a) {
  return a + ENUM_X;
}
