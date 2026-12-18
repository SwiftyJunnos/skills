// expect-reject: nested struct
struct S { struct Inner { int x; }; int y; };
int f() { return 0; }
