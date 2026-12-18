// expect-reject: exceeds the range of 'int'
enum e { A = 2147483647, B };
int f(int a) {
  return a + (int)B;
}
