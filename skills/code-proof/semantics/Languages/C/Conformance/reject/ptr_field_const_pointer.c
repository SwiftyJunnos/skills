// expect-reject: a pointer field must be an object pointer
struct s { int key; int *const p; };
int f(int a) { struct s o = {a}; return o.key; }
