// expect-reject: storage class
int f() { static int c = 0; c++; return c; }
