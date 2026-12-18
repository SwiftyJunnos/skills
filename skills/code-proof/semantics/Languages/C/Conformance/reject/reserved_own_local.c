// expect-reject: reserved name __t (C library)
// lhl-implementation
int f(int a) {
  int __t = a;
  return __t;
}
