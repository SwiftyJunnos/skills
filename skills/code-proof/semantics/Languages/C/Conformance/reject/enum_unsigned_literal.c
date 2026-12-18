// expect-reject: integer literal of type unsigned int converted to int
enum e { A = 5u };
int f(int a) {
  return a + A;
}
