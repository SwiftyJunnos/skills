// expect-reject: qualified type
int f(int a) {
  const volatile int b = a;
  return b;
}
