// expect-reject: unsequenced calls
int f(int a) { int x = a; int y = a; return x++ + y++; }
