// expect-reject: reserved name _Lo
struct span { int _Lo; int hi; };
int f(struct span s) {
  return s.hi;
}
