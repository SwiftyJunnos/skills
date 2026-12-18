// expect-reject: extern global variable
extern int mode;
int mode = 2;
int f(int a) { return a + mode; }
