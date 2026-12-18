// expect-reject: reserved name __t
int f(int a) {
  int __t = a;
  return __t;
}
