// expect-reject: struct spelling struct pt for two struct types
typedef struct { int a; } pt;
struct pt { int z; };
int f(int a) { pt p = { a }; return p.a; }
