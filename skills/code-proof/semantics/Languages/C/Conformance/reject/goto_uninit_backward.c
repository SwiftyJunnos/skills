// expect-reject: read of v.a, which may be uninitialised
struct pr { int a; int b; };
int f(int a) {
  struct pr v;
  v.b = a;
  goto second;
first:
  v.a = 1;
  if (v.b > 3) return v.b;
second:
  v.b++;
  if (v.b < 2) goto first;
  return v.a;
}
