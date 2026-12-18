// expect-reject: jumps forward past a declaration into its scope
int f(int a) {
  if (a) goto skip;
  int x = 5;
skip:
  return a;
}
