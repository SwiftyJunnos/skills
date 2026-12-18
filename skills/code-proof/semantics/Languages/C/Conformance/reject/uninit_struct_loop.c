// expect-reject: read of p.y, which may be uninitialised
struct pt { int x; int y; };
int f(int n) {
  struct pt p;
  p.x = 0;
  for (int i = 0; i < n; i++) p.y = i;
  return p.y;
}
