// expect-reject: the same object passed twice
// A field and the whole struct: not the same object.
struct pt { int x, y; };
static void g(const int *in, struct pt *out) { out->x = *in; out->y = *in; }
int f(int a) {
  struct pt p = { a, 2 };
  g(&p.y, &p);
  return p.x;
}
