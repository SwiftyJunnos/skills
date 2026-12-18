// expect-reject: only signed int and unsigned int
struct s { _Bool a : 1; };
int f(int a) { return a; }
