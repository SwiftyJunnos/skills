// expect-reject: reserved name __errno_location (used by the C library headers)
// lhl-implementation
int __errno_location(void) { return 0; }
