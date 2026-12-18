// expect-reject: read of s, which may be uninitialised
struct span { int lo; int hi; };
static void half(int a, struct span *s) { s->lo = a; }
int f(int a) {
  struct span s;
  half(a, &s);
  return s.lo;
}
