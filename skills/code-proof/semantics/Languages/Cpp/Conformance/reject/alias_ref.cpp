// expect-reject: typedef / using type alias of a reference, pointer or function type
using IntRef = int&;
void bump(IntRef r) { r += 1; }
int f(int x) { bump(x); return x; }
