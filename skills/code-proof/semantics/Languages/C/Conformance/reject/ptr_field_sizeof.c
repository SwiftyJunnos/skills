// expect-reject: use of the pointer field zone
struct tmx { int sec; const char *zone; };
int f(struct tmx t) { return (int)sizeof t.zone + t.sec; }
