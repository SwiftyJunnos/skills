// expect-reject: string literals
// A string literal for a byte buffer.
static int first(const char *s, int n) { return n > 0 ? s[0] : -1; }
int f(int n) { return first("abc", n); }
