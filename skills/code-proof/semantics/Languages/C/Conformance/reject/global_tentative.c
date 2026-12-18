// expect-reject: declared twice
int mode;
int mode = 1;
int f(int a) { return a + mode; }
