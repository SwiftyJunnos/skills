// expect-reject: unnamed field
struct s { unsigned a : 3; unsigned : 5; unsigned b : 2; };
int f(int a) { return a; }
