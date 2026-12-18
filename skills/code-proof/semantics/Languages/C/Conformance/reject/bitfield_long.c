// expect-reject: only signed int and unsigned int
struct s { unsigned long a : 40; };
int f(int a) { return a; }
