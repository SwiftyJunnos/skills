// expect-reject: only signed int and unsigned int
struct s { unsigned char a : 3; };
int f(int a) { return a; }
