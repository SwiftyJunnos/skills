// expect-reject: jumps forward past a declaration into its scope
int f(int a) {
  goto skip;
  int x;
skip:
  x = a;
  return x;
}
