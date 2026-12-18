// expect-reject: read of p.x, which may be uninitialised
struct pt { int x; int y; };
int f(int a) {
  struct pt p;
  p.x += a;
  p.y = 0;
  return p.x;
}
