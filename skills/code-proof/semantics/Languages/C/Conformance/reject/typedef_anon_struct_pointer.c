// expect-reject: anonymous struct or union outside an access to a union member
typedef struct { int a; } *pt_ptr;
int f(int a) { return a; }
