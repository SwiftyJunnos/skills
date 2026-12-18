// expect-reject: reserved name lhl_case0
// A macro named like a function of the oracle harness.
#define lhl_case0 f
int f(void) { return 7; }
