// expect-reject: read of p.y, which may be uninitialised
struct pt { int x; int y; };
int f(int a) {
  struct pt p;
  p.x = a;
  int r = p.y;
  p.y = 0;
  return r + p.x;
}
