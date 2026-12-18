// expect-reject: *p++ of a walked pointer in a loop condition, a conditional operand
// *p++ in a conditional operand: the step would be hoisted out of it.
static void co(const int *in, int *out, int n, int c) { while (n > 0) { *out++ = c ? *in++ : 0; n--; } }
int f(int i) { int a[2] = {i, 2}; int b[2] = {0, 0}; co(a, b, 2, 0); return b[0]; }
