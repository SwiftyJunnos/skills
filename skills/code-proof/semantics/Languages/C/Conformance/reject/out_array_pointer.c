// expect-reject: pointer type
void set(int (*p)[2]) { (*p)[0] = 1; }
int f(int a) { return a; }
