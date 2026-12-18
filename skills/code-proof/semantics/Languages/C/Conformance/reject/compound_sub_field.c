// expect-reject: read beside the call or assignment
struct s { int x; int y; };
int f(int a) {
  struct s v = {a, 1};
  int r = v.y + (v.x *= 2);
  return r;
}
