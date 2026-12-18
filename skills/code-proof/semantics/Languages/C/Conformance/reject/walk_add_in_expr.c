// expect-reject: pointer arithmetic
// *(p + 1): a pointer value formed inside an expression.
static int pe(const int *in) { return *(in + 1); }
int f(int i) { int a[2] = {i, 2}; return pe(a); }
