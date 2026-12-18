// expect-reject: reserved name stdout (a macro of the C library)
struct s { int stdout; };
int f(int a) { struct s v = { a }; return v.stdout; }
