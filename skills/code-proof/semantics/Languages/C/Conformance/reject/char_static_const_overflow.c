// expect-reject: constant initializer with undefined behaviour
static const char t[2] = {(char)(127 << 25), 1};
int f(int i) { return t[i]; }
