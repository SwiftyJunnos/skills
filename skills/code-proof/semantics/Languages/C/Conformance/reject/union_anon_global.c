// expect-reject: anonymous struct or union outside an access to a union member
union { unsigned w; unsigned short h[2]; } g;
unsigned f(unsigned a) { return a; }
