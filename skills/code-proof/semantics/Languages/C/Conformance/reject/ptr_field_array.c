// expect-reject: a pointer field must be an object pointer
struct s { int key; const char *names[2]; };
int f(int a) { struct s o = {a}; return o.key; }
