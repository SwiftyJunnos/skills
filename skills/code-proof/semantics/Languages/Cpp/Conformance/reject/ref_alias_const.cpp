// expect-reject: aliased const and non-const reference arguments
void add(int& dst, const int& src) { dst += src; }
int f(int x) { add(x, x); return x; }
