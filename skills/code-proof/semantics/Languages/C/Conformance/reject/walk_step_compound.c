// expect-reject: *p++ of a walked pointer assigned other than by =
// *p++ += e: the place is read and written.
static void cs(int *out) { *out++ += 1; }
int f(int i) { int a[2] = {i, 2}; cs(a); return a[0]; }
