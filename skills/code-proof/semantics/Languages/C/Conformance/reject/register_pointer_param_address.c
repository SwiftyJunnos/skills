// expect-reject: address of register variable requested
// The register pointer parameter's own address taken.
static void set(register int *p) { int **q = &p; **q = 1; }
int f(void) { int x = 0; set(&x); return x; }
