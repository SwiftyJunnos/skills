// expect-reject: a call with a write to a global variable in a loop condition
int count;
static int step(void) { count++; return count < 5; }
int f(void) { while (step()) {} return count; }
