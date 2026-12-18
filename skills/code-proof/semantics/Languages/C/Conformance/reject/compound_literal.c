// expect-reject: compound literal
struct p { int x; int y; };
int f(int a) {
  struct p q = (struct p){a, 1};
  return q.x;
}
