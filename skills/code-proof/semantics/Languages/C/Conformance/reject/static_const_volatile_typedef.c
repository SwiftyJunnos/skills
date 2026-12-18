// expect-reject: qualified type
typedef int myint;
static const volatile myint x = 1;
int f(int a) {
  return a + x;
}
