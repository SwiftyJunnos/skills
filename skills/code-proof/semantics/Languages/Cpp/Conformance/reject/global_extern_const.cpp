// expect-reject: storage class extern
extern const int kLimit = 5;
int f() { return kLimit; }
