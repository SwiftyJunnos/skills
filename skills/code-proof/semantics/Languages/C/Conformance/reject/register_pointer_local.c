// expect-reject: local d of type int * initialised by a cast of a const pointer parameter
// A register pointer local (a cast-away alias): only parameters may be
// register pointers.
static void set(const int *p) {
  register int *d = (int *)p;
  *d = 1;
}
int f(int a) { set(&a); return a; }
