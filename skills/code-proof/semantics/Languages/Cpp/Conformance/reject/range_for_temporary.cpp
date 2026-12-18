// expect-reject: temporary object with cleanups
struct B { int v[2]; };
B make() { B b{{1, 2}}; return b; }
int f() { int s = 0; for (int x : make().v) s += x; return s; }
