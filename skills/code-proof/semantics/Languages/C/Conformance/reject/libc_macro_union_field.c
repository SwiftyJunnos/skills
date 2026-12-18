// expect-reject: reserved name EOF (a macro of the C library)
union u { unsigned EOF; unsigned short h[2]; };
unsigned f(unsigned a) { union u x; x.EOF = a; return x.h[0]; }
