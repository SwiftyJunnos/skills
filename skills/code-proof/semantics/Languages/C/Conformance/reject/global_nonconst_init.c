// expect-reject: initializer element is not a compile-time constant
int base = 3;
int next = base + 1;
int f(void) { return next; }
