// expect-reject: pointer to a pointer
int get(const int *p) {
  if (&p == 0) return 0;
  return *p;
}
int f(int a) { return get(&a); }
