// expect-reject: bit-field k of enum type
enum e { A, B };
struct s { enum e k : 2; };
int f(struct s v) {
  return v.k;
}
