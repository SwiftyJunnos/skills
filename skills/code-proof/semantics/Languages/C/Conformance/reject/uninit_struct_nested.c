// expect-reject: read of b.hi.y, which may be uninitialised
struct pt { int x; int y; };
struct box { struct pt lo; struct pt hi; };
int f(int a) {
  struct box b;
  b.lo.x = a; b.lo.y = a; b.hi.x = a;
  return b.hi.y;
}
