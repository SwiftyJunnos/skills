// expect-reject: reserved name __builtin_ffs (a keyword or builtin of the compiler)
// lhl-implementation
struct __builtin_ffs { int a; };
int f(struct __builtin_ffs s) { return s.a; }
