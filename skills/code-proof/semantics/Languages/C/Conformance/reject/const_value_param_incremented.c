// expect-reject: cannot assign to variable 'v' with const-qualified type
static int g(const unsigned v) { return (int)v++; }
int f(int a) { return g((unsigned)a); }
