// expect-reject: reserved name _span
struct _span { int lo; int hi; };
int f(struct _span s) {
  return s.hi;
}
