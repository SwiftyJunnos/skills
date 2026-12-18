// expect-reject: does not compile
static const int t[2][2] = {{1, 2}, {3, 4}};
int f(int i) { int r[2] = t[i]; return r[0]; }
