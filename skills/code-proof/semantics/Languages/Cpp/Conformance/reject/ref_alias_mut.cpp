// expect-reject: aliased reference arguments
void sw(int& a, int& b) { int t = a; a = b; b = t; }
int f(int x) { sw(x, x); return x; }
