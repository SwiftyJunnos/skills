// expect-reject: double in a struct field
struct s { double d; int i; };
int f(int a) { struct s v = {1.0, a}; return v.i; }
