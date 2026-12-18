// expect-reject: read of p.y, which may be uninitialised
struct pt { int x; int y; };
int f(int a) {
  struct pt p;
  p.x = a;
  if (a > 0) p.y = 1;
  return p.x + p.y;
}
