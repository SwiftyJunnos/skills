// expect-reject: array decaying to a pointer outside indexing
static const int t[2][2] = {{1, 2}, {3, 4}};
int f(int i) { return t[i] == t[0]; }
