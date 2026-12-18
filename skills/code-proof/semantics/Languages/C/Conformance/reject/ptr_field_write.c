// expect-reject: use of the pointer field zone
#include <stddef.h>
struct tmx { int sec; const char *zone; };
int f(int a) { struct tmx t = {a}; t.zone = NULL; return t.sec; }
