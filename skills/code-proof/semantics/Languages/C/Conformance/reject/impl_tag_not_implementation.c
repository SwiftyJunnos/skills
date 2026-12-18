// expect-reject: reserved name tm (C library)
struct tm { int tm_sec; };
int f(struct tm t) { return t.tm_sec; }
