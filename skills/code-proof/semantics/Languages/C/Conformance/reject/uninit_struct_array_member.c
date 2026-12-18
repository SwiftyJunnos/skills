// expect-reject: an array member
struct v { int n; int a[2]; };
int f(int x) {
  struct v s;
  s.n = x;
  s.a[0] = x;
  s.a[1] = x;
  return s.n;
}
