// expect-reject: the same object passed twice
// Disjoint fields as out-arguments, but the object is also read beside the call.
struct s { int x; int y; };
int both(int *p, int *q) { *p = 1; *q = 2; return 0; }
int f(int a) {
  struct s v = {a, a};
  int r = both(&v.x, &v.y) + v.x;
  return r;
}
