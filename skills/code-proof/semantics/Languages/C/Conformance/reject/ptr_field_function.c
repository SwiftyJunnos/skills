// expect-reject: a pointer field must be an object pointer
struct ops { int key; int (*cmp)(int, int); };
int f(int a) { struct ops o = {a}; return o.key; }
