// expect-reject: address-of operator outside an argument for a pointer parameter
// Only the type-generic builtins are admitted; the typed ones are not.
int f(int a) {
  int r;
  if (__builtin_sadd_overflow(a, 1, &r)) return -1;
  return r;
}
