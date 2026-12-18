// expect-reject: a qualified pointer
// A local alias of a cast-away pointer stays only `T *d = (T *)p;`.
static void set(const int *p) { int *const d = (int *)p; *d = 1; }
int f(int a) { set(&a); return a; }
