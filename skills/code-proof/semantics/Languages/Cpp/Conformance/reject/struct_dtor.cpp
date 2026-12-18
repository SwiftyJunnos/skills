// expect-reject: non-trivial
struct S { int x; ~S() {} };
int f() { return 0; }
