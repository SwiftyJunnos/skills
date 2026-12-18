// expect-reject: address of register variable requested
static void set(int *p) { *p = 1; }
int f(void) {
  register int x = 0;
  set(&x);
  return x;
}
