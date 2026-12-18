// expect-reject: end pointer end assigned after a label
// A use before the assignment, reached again by a backward goto after it
// (clang's -Wuninitialized does not see this path): the assignment would
// run twice.
static int s(const int *p, int n) {
  const int *end;
  int r = 0;
again:
  if (r) r += p != end;
  end = p + n;
  if (r++ < 2) goto again;
  return r;
}
int f(int i) { int a[2] = {i, 2}; return s(a, 2); }
