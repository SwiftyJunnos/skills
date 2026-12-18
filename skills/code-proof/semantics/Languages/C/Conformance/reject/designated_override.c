// expect-reject: does not compile
struct p { int x; int y; };
int f(int a) {
  struct p q = {.x = a, .x = 2};
  return q.x;
}
