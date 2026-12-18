// expect-reject: only signed int and unsigned int
struct s { char a : 3; };
int f(int a) { return a; }
