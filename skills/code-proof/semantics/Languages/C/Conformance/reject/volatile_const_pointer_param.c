// expect-reject: a qualified pointer
static void set(int *const volatile p) { *p = 1; }
int f(int a) { set(&a); return a; }
