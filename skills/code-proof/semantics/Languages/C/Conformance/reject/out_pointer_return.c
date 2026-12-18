// expect-reject: pointer type
int *id(int *p) { return p; }
int f(int a) { *id(&a) = 2; return a; }
