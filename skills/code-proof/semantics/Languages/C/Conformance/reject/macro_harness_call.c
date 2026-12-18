// expect-reject: reserved name putchar
// A macro named like a C library function the harness calls.
#define putchar f
int f(int a) { return a; }
