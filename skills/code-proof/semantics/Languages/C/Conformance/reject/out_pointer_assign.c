// expect-reject: assignment to or of a pointer
void pick(int *p, int *q) { p = q; *p = 1; }
int f(int a, int b) { pick(&a, &b); return a + b; }
