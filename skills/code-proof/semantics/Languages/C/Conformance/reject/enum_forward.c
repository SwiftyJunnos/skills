// expect-reject: forward references to 'enum' types
enum e;
enum e { A };
int f(int a) {
  return a + A;
}
