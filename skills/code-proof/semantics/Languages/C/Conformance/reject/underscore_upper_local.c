// expect-reject: reserved name _Tmp
int f(int a) {
  int _Tmp = a;
  return _Tmp;
}
