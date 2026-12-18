// expect-reject: end pointer end compared with or subtracted from other than its walked pointer
// Two different end pointers' operands: an end pointer against a pointer
// formed from a non-walked expression (p + k + j).
static int s(const int *p, int n) {
  const int *end = p + n;
  return p[0] + (p + 1 + 1 < end);
}
int f(int i) { int a[3] = {i, 2, 3}; return s(a, 3); }
