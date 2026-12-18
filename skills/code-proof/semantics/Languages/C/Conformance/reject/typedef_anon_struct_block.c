// expect-reject: declaration in a block
int f(int x) {
  typedef struct { int a; } lt;
  lt v = { x };
  return v.a;
}
