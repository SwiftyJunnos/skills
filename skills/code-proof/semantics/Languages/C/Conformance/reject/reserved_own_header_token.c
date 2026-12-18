// expect-reject: reserved name __nptr (used by the C library headers)
// lhl-implementation
typedef int __nptr;
__nptr f(__nptr a) { return a; }
