// expect-reject: non-trivial
struct S { int x; S() : x(0) {} };
int f() { return 0; }
