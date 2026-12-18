// expect-reject: object size over 65536 bytes
static const int t[129][128] = {{0}};
int f(int i) { return t[i][0]; }
