// expect-reject: anonymous struct or union outside an access to a union member
typedef union { unsigned w; struct { unsigned short lo, hi; } s; } W;
int f(unsigned a) { W u; u.w = a; return sizeof(u.s); }
