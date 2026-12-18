// expect-reject: sizeof and _Alignof
int f(int a) {
  return (int)_Alignof(long) + a;
}
