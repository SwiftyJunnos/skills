// expect-reject: enumeration types with a fixed underlying type
enum e : long { A };
int f(int a) {
  return a + A;
}
