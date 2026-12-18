// expect-reject: typedef / using type alias of a reference, pointer or function type
using Fn = int(int);
int f(int x) { return x; }
