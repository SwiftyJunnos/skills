// expect-reject: non-trivial class member
struct S { int x; int get() { return x; } };
int f() { return 0; }
