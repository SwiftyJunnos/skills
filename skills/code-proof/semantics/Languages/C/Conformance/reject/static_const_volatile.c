// expect-reject: qualified type
static const volatile int limit = 10;
int f(int a) {
  return a < limit;
}
