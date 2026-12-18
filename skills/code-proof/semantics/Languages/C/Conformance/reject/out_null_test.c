// expect-reject: null test of a pointer
int get(const int *p) {
  if (!p) return 0;
  return *p;
}
int f(int a) { return get(&a); }
