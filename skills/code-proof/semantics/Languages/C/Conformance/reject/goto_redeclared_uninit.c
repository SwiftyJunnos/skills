// expect-reject: read of t.a, which may be uninitialised
struct pr { int a; int b; };
int f(int n) {
  int k = 0;
  int s = 0;
again:;
  struct pr t;
  if (k > 0) s += t.a;
  t.a = k;
  k++;
  if (k < n) goto again;
  return s;
}
