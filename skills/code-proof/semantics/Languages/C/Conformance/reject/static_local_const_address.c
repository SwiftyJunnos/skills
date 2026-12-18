// expect-reject: address of a static const object
int get(const int *p) { return *p; }
int f(int a) {
  static const int k = 3;
  return get(&k) + a;
}
