// expect-reject: pointer argument other than &x
void set(int *p) { *p = 1; }
void via(const int *q) { set((int *)q); }
int f(int a) { via(&a); return a; }
