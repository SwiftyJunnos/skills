// expect-reject: struct spelling struct pt for two struct types
struct pt { int z; };
typedef struct { int a; } pt;
int f(int a) { pt p = { a }; return p.a; }
