// expect-reject: discards qualifiers
void set(int *p) { *p = 1; }
void via(const int *q) { set(q); }
int f(int a) { via(&a); return a; }
