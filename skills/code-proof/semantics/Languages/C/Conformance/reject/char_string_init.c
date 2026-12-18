// expect-reject: string literals
static const char name[4] = "abc";
int f(int i) { return name[i]; }
