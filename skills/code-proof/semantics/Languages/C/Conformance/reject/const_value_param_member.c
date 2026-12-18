// expect-reject: with const-qualified type
struct P { int a; };
int f(const struct P p) {
  p.a = 1;
  return p.a;
}
