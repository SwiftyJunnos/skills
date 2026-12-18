// expect-reject: reference type
struct S { int& r; };
int f() { return 0; }
