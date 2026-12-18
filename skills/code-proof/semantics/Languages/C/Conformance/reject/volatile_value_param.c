// expect-reject: qualified type volatile int
int f(const volatile int a) {
  return a;
}
