// expect-reject: sizeof of a type with a bit-field
struct flags { unsigned a : 3; unsigned b : 5; };
int f(int a) {
  return (int)sizeof(struct flags) + a;
}
