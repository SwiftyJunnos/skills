// expect-reject: nested struct definition
typedef struct { int a; struct { int b; } in; } pt;
int f(int a) { pt p = { a, { a } }; return p.in.b; }
