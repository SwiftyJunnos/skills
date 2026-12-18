// expect-reject: use of the pointer field zone
struct tmx { int sec; const char *zone; };
static const struct tmx e = {1, 0};
int f(int a) { return a + e.sec; }
