// expect-reject: qualified type
typedef int myint;
int f(int a) {
  volatile myint x = a;
  return x;
}
