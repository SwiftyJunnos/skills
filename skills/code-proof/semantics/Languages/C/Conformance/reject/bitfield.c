// expect-reject: bit-field
struct s { int a : 3; };
int f(int a) {
  return a;
}
