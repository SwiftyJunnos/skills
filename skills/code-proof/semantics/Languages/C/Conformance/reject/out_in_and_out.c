// expect-reject: the same object passed twice
void add(int *p, const int *q) { *p += *q; *p += *q; }
int f(int a) {
  add(&a, &a);
  return a;
}
