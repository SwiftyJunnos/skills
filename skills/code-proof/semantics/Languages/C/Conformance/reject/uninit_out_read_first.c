// expect-reject: passed as &acc to add, which may read *p before writing it
static void add(int v, int *p) { *p += v; }
int f(int a) {
  int acc;
  add(a, &acc);
  return acc;
}
