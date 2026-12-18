// expect-reject: storage class extern
int f(int a) {
  extern int g;
  return a;
}
