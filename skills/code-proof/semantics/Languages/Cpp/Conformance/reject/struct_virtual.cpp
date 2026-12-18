// expect-reject: non-trivial
struct S { int x; virtual int get() { return x; } };
int f() { return 0; }
