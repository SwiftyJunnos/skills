// expect-reject: EnumDecl in struct
struct S { enum Kind { A, B } k; int v; };
int f() { S s{S::B, 1}; return s.v; }
