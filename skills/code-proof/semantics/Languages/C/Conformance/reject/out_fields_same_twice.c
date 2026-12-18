// expect-reject: the same object passed twice
// The same field as both out-arguments: one object.
struct s { int x; int y; };
void both(int *p, int *q) { *p = 1; *q = 2; }
int f(int a) {
  struct s v = {a, a};
  both(&v.x, &v.x);
  return v.x;
}
