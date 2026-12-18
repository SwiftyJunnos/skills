// expect-reject: declaration in a block of struct (anonymous)
int f(int x) {
  struct { int a; } s;
  s.a = x;
  return s.a;
}
