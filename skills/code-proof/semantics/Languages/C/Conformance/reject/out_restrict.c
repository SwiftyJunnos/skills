// expect-reject: a qualified pointer
void set(int *restrict p) { *p = 1; }
int f(int a) { set(&a); return a; }
