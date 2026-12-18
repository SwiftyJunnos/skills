// expect-reject: a call with a write to a global variable in a loop condition or a conditional operand
int count;
static int step(void) { count++; return 1; }
int f(int a) { return a && step(); }
