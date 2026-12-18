// expect-reject: read of v.a, which may be uninitialised
struct pr { int a; int b; };
int f(int a) {
  struct pr v;
  v.b = 0;
  if (a) goto out;
  v.a = 1;
out:
  return v.a + v.b;
}
