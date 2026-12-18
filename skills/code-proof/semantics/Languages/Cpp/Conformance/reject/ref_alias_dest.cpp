// expect-reject: assignment target aliases
int bump(int& a) { a += 1; return a; }
int f(int x) { x = bump(x); return x; }
