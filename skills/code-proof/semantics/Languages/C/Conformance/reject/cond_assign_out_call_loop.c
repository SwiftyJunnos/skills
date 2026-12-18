// expect-reject: a call with an out-parameter in a loop condition
static int next(int *s) { *s += 1; return *s; }
int f(int a) {
  int s = 0, x = 0;
  while ((x = next(&s)) < a) {}
  return x;
}
