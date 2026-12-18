// expect-reject: overlapping objects
struct p { int a; int b; };
static int g(struct p *q, int v) {
  q->a = q->a = v;
  return q->b;
}
int f(int v) {
  struct p s = { 1, 2 };
  return g(&s, v) + s.a;
}
