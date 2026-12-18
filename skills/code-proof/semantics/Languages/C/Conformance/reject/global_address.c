// expect-reject: address of a global variable
int flags;
void set(int *p) { *p = 1; }
int f(void) { set(&flags); return flags; }
