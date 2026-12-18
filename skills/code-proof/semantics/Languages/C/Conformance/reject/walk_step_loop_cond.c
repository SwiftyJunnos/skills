// expect-reject: *p++ of a walked pointer in a loop condition, a conditional operand
// *p++ in a loop condition.
static int sc(const int *in, int n) { int s = 0; while (n > 0 && *in++ > 0) { s++; n--; } return s; }
int f(int i) { int a[2] = {i, 2}; return sc(a, 2); }
