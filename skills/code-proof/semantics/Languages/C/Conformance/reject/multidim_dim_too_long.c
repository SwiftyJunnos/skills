// expect-reject: array length 4097 outside 1..4096
static const unsigned char t[4097][1] = {{0}};
int f(int i) { return t[i][0]; }
