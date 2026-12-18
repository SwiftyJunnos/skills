// expect-reject: qualified type
volatile int flags;
int f(void) { flags = 1; return flags; }
