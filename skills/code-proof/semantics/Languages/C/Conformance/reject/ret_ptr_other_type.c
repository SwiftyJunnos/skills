// expect-reject: (result of get): other than its out-parameter
// The result points to an int, but only a struct bd * parameter is there.
struct bd { int a; };
static int *get(struct bd *b) { b->a = 1; return &b->a; }
int f(void) { struct bd t = { 0 }; get(&t); return t.a; }
