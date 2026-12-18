// expect-reject: address of an array element
// &p[i] of a walked pointer passed on.
static void set(int *p) { *p = 1; }
static void each(int *p, int n) { for (int i = 0; i < n; i++) set(&p[i]); }
int f(int i) { int a[2] = {i, 2}; each(a, 2); return a[0]; }
