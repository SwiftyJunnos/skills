// expect-reject: extern global variable
extern int mode;
int f(int a) { return a + mode; }
