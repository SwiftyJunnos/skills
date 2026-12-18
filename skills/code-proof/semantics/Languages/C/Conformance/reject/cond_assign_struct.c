// expect-reject: temporary object
struct pt { int x, y; };
int f(int a) {
  struct pt p = { 0, 0 }, q = { a, a };
  if ((p = q).x > 0) return p.y;
  return 0;
}
