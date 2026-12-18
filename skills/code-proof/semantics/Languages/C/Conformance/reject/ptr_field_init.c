// expect-reject: use of the pointer field zone
struct tmx { int sec; const char *zone; };
int f(int a) { struct tmx t = {a, 0}; return t.sec; }
