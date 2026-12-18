// expect-reject: EnumDecl in a struct
struct s { enum { A, B } k; };
int f(struct s v) {
  return v.k == B;
}
