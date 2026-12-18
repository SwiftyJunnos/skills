// expect-reject: unsequenced
int f(int a) { int x = a; return x++ + x; }
