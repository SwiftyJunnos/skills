// expect-reject: anonymous struct or union outside an access to a union member
typedef struct { int a; } pair_arr[2];
int f(int a) { return a; }
