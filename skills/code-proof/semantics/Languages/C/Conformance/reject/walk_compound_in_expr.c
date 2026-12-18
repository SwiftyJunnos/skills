// expect-reject: pointer dereference of other than a pointer parameter
// p += k as the operand of an expression.
static int ce(const int *p) { int s = *(p += 1); return s; }
int f(int i) { int a[2] = {i, 2}; return ce(a); }
