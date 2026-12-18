// expect-reject: chained assignment to a bit-field
struct bf { unsigned int lo : 3; unsigned int hi : 5; };
int f(int v) {
  struct bf s = { 0, 0 };
  int i;
  i = s.lo = v;
  return i + s.hi;
}
