// expect-reject: pointer or class conversion
int f() { int* p = nullptr; return p == nullptr ? 1 : 0; }
