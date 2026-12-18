// expect-reject: address of bit-field requested
struct s { unsigned a : 3; };
void set(unsigned *p) { *p = 9; }
int f(int a) {
  struct s v = {0};
  set(&v.a);
  return v.a + a;
}
