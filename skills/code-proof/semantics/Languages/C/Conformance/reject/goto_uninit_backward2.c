// expect-reject: read of v.a, which may be uninitialised
struct pr { int a; int b; };
int f(int a) {
  int x = 0;
  struct pr v;
  v.b = 0;
again:
  x += v.b;
  if (x > 3) return v.a;
  v.a = a;
  v.b = 1;
  goto again;
}
