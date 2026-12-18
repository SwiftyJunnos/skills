// expect-reject: cannot assign to variable 'p' with const-qualified type
static int other;
static void set(int *const p) { p = &other; *p = 1; }
int f(int a) { set(&a); return a; }
