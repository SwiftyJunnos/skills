// expect-reject: anonymous struct or union outside an access to a union member
typedef const struct { int a; } cpt;
int f(cpt p) { return p.a; }
