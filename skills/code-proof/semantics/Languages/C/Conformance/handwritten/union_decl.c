// A union declared and not used (reject/union_decl.c, with a `_Bool`
// member, stays rejected).
union u { int a; unsigned b; };
int f(int a) {
  return a;
}
// lhl-case: f [3]
